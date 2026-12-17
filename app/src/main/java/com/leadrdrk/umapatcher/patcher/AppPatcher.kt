package com.leadrdrk.umapatcher.patcher

import android.app.PendingIntent
import android.content.Context
import android.content.Intent
import android.content.pm.PackageInfo
import android.content.pm.PackageInstaller
import android.content.pm.PackageManager
import android.net.Uri
import android.os.Build
import android.os.StatFs
import android.provider.OpenableColumns
import android.text.format.Formatter
import android.util.Log
import androidx.datastore.preferences.core.edit
import com.leadrdrk.umapatcher.R
import com.leadrdrk.umapatcher.core.GameChecker
import com.leadrdrk.umapatcher.core.GitHubReleases
import com.leadrdrk.umapatcher.core.PrefKey
import com.leadrdrk.umapatcher.core.PluginManager
import com.leadrdrk.umapatcher.core.dataStore
import com.leadrdrk.umapatcher.core.getPrefValue
import com.leadrdrk.umapatcher.shizuku.ShizukuInstaller
import com.leadrdrk.umapatcher.shizuku.ShizukuState
import com.leadrdrk.umapatcher.utils.bytesToHex
import com.leadrdrk.umapatcher.utils.downloadFileAndDigestSHA256
import com.leadrdrk.umapatcher.utils.fetchJson
import com.leadrdrk.umapatcher.utils.ksFile
import com.leadrdrk.umapatcher.utils.universalKsFile
import com.leadrdrk.umapatcher.utils.workDir
import com.leadrdrk.umapatcher.zip.ZipExtractor
import com.reandroid.apk.ApkModule
import com.reandroid.archive.Archive
import com.reandroid.archive.FileInputSource
import com.reandroid.archive.WriteProgress
import com.reandroid.archive.ZipEntryMap
import com.topjohnwu.superuser.Shell
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.delay
import kotlinx.coroutines.runBlocking
import kotlin.coroutines.resume
import kotlin.coroutines.suspendCoroutine
import net.lingala.zip4j.ZipFile
import net.lingala.zip4j.model.ZipParameters
import net.lingala.zip4j.model.enums.CompressionMethod
import net.lingala.zip4j.progress.ProgressMonitor
import rikka.shizuku.Shizuku
import rikka.shizuku.ShizukuBinderWrapper
import java.io.File
import java.io.IOException
import java.net.URL

private const val MOD_ARM64_LIB_NAME = "libmain-arm64-v8a.so"
private const val APK_ARM64_LIB_DIR = "lib/arm64-v8a"
private const val APK_ARM64_LIB_PATH = "$APK_ARM64_LIB_DIR/libmain.so"
private const val APK_ORIG_ARM64_LIB_PATH = "$APK_ARM64_LIB_DIR/libmain_orig.so"
private const val APK_ORIG_APK_LIB_PATH = "$APK_ARM64_LIB_DIR/liborig_apk.so"
private const val APK_BRIDGE_ARM64_LIB_PATH = "$APK_ARM64_LIB_DIR/libuma_bridge.so"
private const val LIBMAIN_PROXY_ASSET = "libmain_proxy_arm64.so"
private const val ORIG_BASE_COPY_NAME = "orig_base_input.apk"
private const val CLASSES6_NAME = "classes6.dex"
private const val CLASSES6_PATCHED_ASSET = "classes6_patched.dex"
private const val CLASSES6_ORIG_CRC = 0xad4ec930L
private const val CLASSES6_PATCHED_CRC = 0xca160f7dL
private const val CLASSES6_SIZE = 2992L

private const val LEGACY_MOUNT_SCRIPT_DIR = "/data/adb/umapatcher"

private val Context.libsDir: File
    get() = filesDir.resolve("libs")

private val Context.modArm64Lib: File
    get() = libsDir.resolve(MOD_ARM64_LIB_NAME)

private val Context.apkExtractDir: File
    get() = workDir.resolve("apk_extract")

private val Context.xapkExtractDir: File
    get() = workDir.resolve("xapk_extract")

class AppPatcher(
    private val fileUris: Array<Uri>,
    private val install: Boolean,
    private val directInstall: Boolean,
    private val shizukuInstall: Boolean,
    private val customSoUri: Uri? = null,
    private val mergeApks: Boolean = false,
    private val legacyInstall: Boolean = false
): Patcher() {
    override fun run(context: Context): Boolean {
        if (directInstall && !isDirectInstallAllowed(context))
            return false

        if (!directInstall && fileUris.isNotEmpty() && !checkStorageSpace(context))
            return false

        val libVer = if (customSoUri != null) {
            runBlocking { copyCustomSo(context) } ?: return false
            "custom"
        } else {
            runBlocking { syncModLibs(context) } ?: return false
        }
        log(context.getString(R.string.using_app_lib_ver).format(libVer))

        if (directInstall)
            return runDirectInstall(context)

        if (fileUris.size == 1) {
            return runBlocking {
                runXapkOrFullApk(context, (copyInputFiles(context) ?: return@runBlocking false)[0])
            }
        }
        else if (fileUris.size > 1) {
            return runBlocking { runSplitApks(context) }
        }

        return false
    }

    private fun checkStorageSpace(context: Context): Boolean {
        var totalSize = 0L
        var multiplier = if (fileUris.size > 1) 2 else 3
        for (uri in fileUris) {
            val cursor = try {
                context.contentResolver.query(uri, null, null, null, null)
            } catch (_: Exception) {
                continue
            }
            cursor?.use {
                if (it.moveToFirst()) {
                    val sizeIndex = it.getColumnIndex(OpenableColumns.SIZE)
                    if (sizeIndex >= 0 && !it.isNull(sizeIndex))
                        totalSize += it.getLong(sizeIndex)
                    val nameIndex = it.getColumnIndex(OpenableColumns.DISPLAY_NAME)
                    val name = if (nameIndex >= 0) it.getString(nameIndex) else null
                    if (name != null && name.endsWith(".xapk", ignoreCase = true))
                        multiplier = 2
                }
            }
        }
        if (totalSize <= 0L) return true

        val requiredBytes = totalSize * multiplier
        val availableBytes = StatFs(context.workDir.path).availableBytes
        if (availableBytes >= requiredBytes) return true

        val missingSpace = Formatter.formatFileSize(context, requiredBytes - availableBytes)
        log(context.getString(R.string.insufficient_storage).format(missingSpace))

        return false
    }

    private fun runDirectInstall(context: Context): Boolean {
        // Check and remove legacy mount script
        if (RootUtils.testDirectory(LEGACY_MOUNT_SCRIPT_DIR)) {
            task = context.getString(R.string.removing_legacy_files)
            progress = -1f

            if (isApkMounted(context)) unmountApk(context)
            RootUtils.removeDirectory(LEGACY_MOUNT_SCRIPT_DIR)
        }

        task = context.getString(R.string.installing)
        progress = -1f

        val modArm64Lib = context.modArm64Lib

        val packageInfo = GameChecker.getPackageInfo(context.packageManager) ?: return false
        val appApkDir = File(packageInfo.applicationInfo.publicSourceDir).parentFile ?: return false

        val arm64LibDir = appApkDir.resolve("lib/arm64")

        if (RootUtils.testDirectory(arm64LibDir.path)) {
            if (installModLib(context, modArm64Lib, arm64LibDir)) {
                installPlugins(context, arm64LibDir, isDirectInstall = true)
            } else {
                return false
            }
        }
        else {
            log(context.getString(R.string.app_lib_dir_not_found))
            return false
        }

        runBlocking { syncInternalFilesMarker(context, packageInfo) }

        return true
    }

    private suspend fun syncInternalFilesMarker(context: Context, packageInfo: PackageInfo) {
        val dataDir = packageInfo.applicationInfo.dataDir ?: return
        val filesDir = File(dataDir, "files")
        val marker = filesDir.resolve(ExtensionsPatcher.INTERNAL_FILES_MARKER_NAME)

        if (context.getPrefValue(PrefKey.USE_INTERNAL_FILES_DIR) as Boolean) {
            val uid = packageInfo.applicationInfo.uid.toString()
            val fileContext = RootUtils.getFileContext(dataDir)

            if (RootUtils.testFile(marker.path)) {
                if (fileContext != null) RootUtils.chcon(marker.path, fileContext)
                return
            }

            if (!RootUtils.testDirectory(filesDir.path)) {
                if (RootUtils.createDirectory(filesDir.path).isSuccess) {
                    RootUtils.chown(filesDir.path, "$uid:$uid")
                    RootUtils.chmod(filesDir.path, "700")
                    if (fileContext != null) RootUtils.chcon(filesDir.path, fileContext)
                }
            }

            val res = RootUtils.createFile(marker.path)
            if (res.isSuccess) {
                RootUtils.chown(marker.path, "$uid:$uid")
                RootUtils.chmod(marker.path, "644")
                if (fileContext != null) RootUtils.chcon(marker.path, fileContext)
                log(context.getString(R.string.internal_files_marker_added))
            } else {
                var reason = res.out.orEmpty().joinToString(" ").trim()
                if (reason.isEmpty()) reason = "exit ${res.code}"
                log(context.getString(R.string.internal_files_marker_failed).format(reason))
            }
        } else if (RootUtils.testFile(marker.path)) {
            RootUtils.removeFile(marker.path)
        }
    }

    private fun installModLib(context: Context, modLib: File, libDir: File): Boolean {
        val lib = libDir.resolve("libmain.so")
        val origLib = libDir.resolve("libmain_orig.so")
        val bridgeLib = libDir.resolve("libuma_bridge.so")
        if (!RootUtils.testFile(origLib.path)) {
            RootUtils.moveGameLibrary(lib.path, origLib.path)
                .isSuccess || return false
        }

        // Reference layout: libmain.so = proxy, libuma_bridge.so = mod library
        val proxyTmp = File(context.cacheDir, LIBMAIN_PROXY_ASSET)
        try {
            context.assets.open(LIBMAIN_PROXY_ASSET).use { input ->
                proxyTmp.outputStream().use { output -> input.copyTo(output) }
            }
        }
        catch (_: IOException) {
            return false
        }
        val proxyCopied = RootUtils.copyGameLibrary(proxyTmp.path, lib.path).isSuccess
        proxyTmp.delete()
        if (!proxyCopied) return false

        RootUtils.copyGameLibrary(modLib.path, bridgeLib.path)
            .isSuccess || return false

        return true
    }

    private suspend fun runXapkOrFullApk(context: Context, file: File): Boolean {
        val fileHeaders = ZipFile(file).use { it.fileHeaders }
        val zip = ZipExtractor.maybeMapped(file)

        // Detect file type without extracting first
        for (header in fileHeaders) {
            if (header.fileName.endsWith(".apk")) {
                log(context.getString(R.string.detected_xapk_file))
                return runXapk(context, zip)
            }
            else if (header.fileName == "classes.dex") {
                log(context.getString(R.string.detected_apk_file))
                return runFullApk(context, zip)
            }
        }

        zip.close()
        log(context.getString(R.string.invalid_apk_file))
        return false
    }

    private suspend fun runXapk(context: Context, zip: ZipExtractor): Boolean {
        // Extract the XAPK file
        val extractDir = context.xapkExtractDir
        extractZipWithProgress(context, zip, extractDir)
        zip.close()
        zip.file.delete()

        // Patch the split APKs
        try {
            val apkFiles = extractDir.listFiles { _, name -> name.endsWith(".apk") } ?: return false
            if (!patchSplitApks(context, apkFiles))
                return false

            return when {
                shizukuInstall -> {
                    val externalFiles = moveToExternalForShizuku(context, apkFiles) ?: return false
                    val success = installApksShizuku(context, externalFiles)
                    externalFiles.firstOrNull()?.parentFile?.deleteRecursively()
                    success
                }
                install -> installApks(context, apkFiles)
                legacyInstall -> mergeAndInstallLegacy(context, apkFiles)
                else -> createAndSaveXapk(context, apkFiles)
            }
        }
        catch (ex: Exception) {
            logException(ex)
            return false
        }
        finally {
            task = context.getString(R.string.cleaning_up)
            progress = -1f

            extractDir.deleteRecursively()
            context.apkExtractDir.deleteRecursively()
        }
    }

    private suspend fun runFullApk(context: Context, zip: ZipExtractor): Boolean {
        try {
            if (!patchApk(context, zip))
                return false

            return when {
                shizukuInstall -> {
                    val externalFiles = moveToExternalForShizuku(context, arrayOf(zip.file)) ?: return false
                    val success = installApksShizuku(context, externalFiles)
                    externalFiles.firstOrNull()?.parentFile?.deleteRecursively()
                    success
                }
                install -> installApks(context, arrayOf(zip.file))
                legacyInstall -> {
                    val stagedApk = context.workDir.resolve("legacy_install.apk")
                    stagedApk.delete()
                    copyFileProgress(zip.file, stagedApk)
                    installLegacyOrFallback(context, stagedApk)
                }
                else -> {
                    val success = saveFile("patched-${System.currentTimeMillis()}.apk", zip.file)
                    log(
                        if (success) context.getString(R.string.file_saved)
                        else context.getString(R.string.failed_to_save_file)
                    )
                    success
                }
            }
        }
        catch (ex: Exception) {
            logException(ex)
            return false
        }
        finally {
            task = context.getString(R.string.cleaning_up)
            progress = -1f

            zip.close()
            zip.file.delete()
            context.apkExtractDir.deleteRecursively()
        }
    }

    private suspend fun runSplitApks(context: Context): Boolean {
        log(context.getString(R.string.patching_as_split_apks))
        val files = copyInputFiles(context, ".apk") ?: return false
        try {
            if (!patchSplitApks(context, files))
                return false

            return when {
                shizukuInstall -> {
                    val externalFiles = moveToExternalForShizuku(context, files) ?: return false
                    val success = installApksShizuku(context, externalFiles)
                    externalFiles.firstOrNull()?.parentFile?.deleteRecursively()
                    success
                }
                install -> if (mergeApks) mergeAndSaveApk(context, files, install = true)
                else installApks(context, files)
                legacyInstall -> mergeAndInstallLegacy(context, files)
                mergeApks -> mergeAndSaveApk(context, files)
                else -> createAndSaveXapk(context, files)
            }
        }
        catch (ex: Exception) {
            logException(ex)
            return false
        }
        finally {
            task = context.getString(R.string.cleaning_up)
            progress = -1f

            files.forEach { it.delete() }
            context.apkExtractDir.deleteRecursively()
        }
    }

    private fun copyInputFiles(context: Context, ext: String = ""): Array<File>? {
        return Array(fileUris.size) {
            val filename = "file$it$ext"
            val file = context.workDir.resolve(filename)

            task = if (fileUris.size > 1) context.getString(R.string.copying_file_name).format(filename)
                else context.getString(R.string.copying_file)
            progress = -1f

            val input = try {
                context.contentResolver.openInputStream(fileUris[it])
            } catch (ex: Exception) {
                logException(ex)
                null
            }
            input.use { stream ->
                if (stream == null) {
                    log(context.getString(R.string.failed_to_read_file).format(filename))
                    return null
                }

                file.outputStream().use { output ->
                    stream.copyTo(output)
                }
            }

            file
        }
    }

    private enum class SplitApkType {
        BASE,
        CONFIG_ARM64
    }

    private suspend fun patchSplitApks(context: Context, files: Array<File>): Boolean {
        val extractDir = context.apkExtractDir
        val res = run {
            var success = true
            useZipExtractors(files) { zipFiles ->
                val processedSplits = mutableMapOf<SplitApkType, Boolean>()
                // Process base-like splits first so the pristine base copy can be
                // embedded into the config split's lib dir while patching it.
                val ordered = zipFiles.sortedByDescending { z ->
                    runCatching { z.fileHeaders.any { h -> h.fileName == "classes.dex" } }
                        .getOrDefault(false)
                }
                for (zip in ordered) {
                    try {
                        if (!runBlocking { patchApk(context, zip, processedSplits) }) {
                            success = false
                            return@useZipExtractors
                        }
                    }
                    catch (ex: Exception) {
                        logException(ex)
                        success = false
                        return@useZipExtractors
                    }
                }

                if (processedSplits[SplitApkType.BASE] != true) {
                    log(context.getString(R.string.apk_splits_missing_base))
                    success = false
                }

                if (processedSplits[SplitApkType.CONFIG_ARM64] != true) {
                    log(context.getString(R.string.apk_files_missing_lib))
                    success = false
                }
            }

            success
        }

        extractDir.deleteRecursively()
        return res
    }

    private fun useZipExtractors(files: Array<File>, callback: (Array<ZipExtractor>) -> Unit) {
        val zipFiles = Array(files.size) {
            ZipExtractor.maybeMapped(files[it])
        }
        callback(zipFiles)
        zipFiles.forEach { it.close() }
    }

    private suspend fun extractZipWithProgress(context: Context, zip: ZipExtractor, extractDir: File) {
        task = context.getString(R.string.extracting_file).format(zip.file.name)
        progress = -1f

        extractDir.deleteRecursively()
        zip.extractAll(extractDir) { progress = it }
    }

    private suspend fun monitorZipProgress(zip: ZipFile) {
        val progressMonitor = zip.progressMonitor
        while (!progressMonitor.state.equals(ProgressMonitor.State.READY)) {
            progress = progressMonitor.percentDone / 100f
            delay(100)
        }
    }

    private suspend fun patchApk(
        context: Context,
        zip: ZipExtractor,
        processedSplits: MutableMap<SplitApkType, Boolean>? = null
    ): Boolean {
        // Build do not compress list
        val doNotCompress = zip.fileHeaders
            .filter { it.compressionMethod == CompressionMethod.STORE }
            .map { it.fileName }
            .toSet()

        // Extract file
        val file = zip.file
        val filename = file.name

        val extractDir = context.apkExtractDir
        extractZipWithProgress(context, zip, extractDir)
        zip.close()

        // Keep a pristine copy of a base split: it is embedded as liborig_apk.so
        // so the game's integrity check can read the original bytes even though
        // the installed apk was re-zipped and re-signed.
        if (extractDir.resolve("classes.dex").isFile) {
            runCatching {
                file.copyTo(context.workDir.resolve(ORIG_BASE_COPY_NAME), overwrite = true)
            }
        }

        file.delete()

        // Check manifest
        if (!extractDir.resolve("AndroidManifest.xml").isFile) {
            log(context.getString(R.string.invalid_apk_file_name).format(filename))
            return false
        }

        // Detect apk type / Patch the lib files
        task = context.getString(R.string.patching)
        progress = -1f

        val arm64Lib = extractDir.resolve(APK_ARM64_LIB_PATH)
        val classesDex = extractDir.resolve("classes.dex")
        var processed = false
        var libPatched = false

        fun isInvalidSplit(splitType: SplitApkType): Boolean {
            if (processedSplits == null) return false
            log(context.getString(R.string.detected_apk_split).format(splitType.name))

            if (processed) {
                log(context.getString(R.string.invalid_split_apk_multiple_type))
                return true
            }

            if (processedSplits[splitType] == true) {
                log(
                    context.getString(R.string.invalid_apk_splits_duplicate)
                        .format(splitType.name)
                )
                return true
            }

            return false
        }

        fun patchArchLibs(
            splitType: SplitApkType,
            lib: File,
            modLib: File,
            origLibPath: String
        ): Boolean {
            if (isInvalidSplit(splitType)) return false

            // Only create the orig lib if it hasn't existed yet to allow updating an already patched apk
            val origLib = extractDir.resolve(origLibPath)
            if (!origLib.exists()) {
                lib.renameTo(origLib)
            }

            // Reference layout: libmain.so is the small proxy (it runs the
            // original libmain's JNI_OnLoad, preloads libunity, then dlopens
            // libuma_bridge.so and calls uma_android_init() once rendering is
            // active). The mod library goes into the libuma_bridge.so slot.
            runCatching {
                context.assets.open(LIBMAIN_PROXY_ASSET).use { input ->
                    lib.outputStream().use { output -> input.copyTo(output) }
                }
            }.onFailure {
                log(context.getString(R.string.proxy_install_failed).format(it.message))
                return false
            }
            modLib.copyTo(extractDir.resolve(APK_BRIDGE_ARM64_LIB_PATH), overwrite = true)
            log(context.getString(R.string.bridge_lib_installed))

            val libDir = lib.parentFile!!
            patchUnityLib(context, libDir)

            val origBase = context.workDir.resolve(ORIG_BASE_COPY_NAME)
            if (origBase.isFile) {
                runCatching { origBase.copyTo(libDir.resolve("liborig_apk.so"), overwrite = true) }
                    .onSuccess { log(context.getString(R.string.liborig_apk_embedded)) }
            }

            log(context.getString(R.string.libraries_patched).format(libDir.name))
            processed = true
            libPatched = true
            processedSplits?.put(splitType, true)

            return true
        }

        if (arm64Lib.exists()) {
            patchArchLibs(
                splitType = SplitApkType.CONFIG_ARM64,
                lib = arm64Lib,
                modLib = context.modArm64Lib,
                origLibPath = APK_ORIG_ARM64_LIB_PATH
            ) || return false
            installPlugins(context, arm64Lib.parentFile!!)
        }

        if (classesDex.exists()) {
            val splitType = SplitApkType.BASE
            if (isInvalidSplit(splitType)) return false
            processed = true
            processedSplits?.put(splitType, true)

            patchClasses6(context, extractDir)

            patchExtensions(context, extractDir)
        }

        if (!processed) {
            if (processedSplits == null) {
                log(context.getString(R.string.invalid_apk_file_name).format(filename))
                return false
            }

            // Neither a base split nor an arm64 config split: it's some other
            // split type (density, language, another ABI, ...). Pass it through
            // unchanged (it still gets repacked and re-signed with the set) so
            // that split sets with extra files can be patched as well.
            log(context.getString(R.string.passing_through_split).format(filename))
            processed = true
        }

        // Check if libs are patched if this is a full apk
        if (processedSplits == null && !libPatched) {
            log(context.getString(R.string.apk_files_missing_lib))
            return false
        }

        // Create new apk file
        task = context.getString(R.string.creating_file).format(filename)
        progress = -1f

        val zipEntryMap = ZipEntryMap()
        val prefixLen = extractDir.canonicalPath.length + 1
        var fileCount = 0
        extractDir.walkTopDown().forEach { child ->
            if (child.isFile) {
                val name = child.canonicalPath.substring(prefixLen)
                val inputSource = FileInputSource(child, name).apply {
                    if (doNotCompress.contains(name)) method = Archive.STORED
                }
                zipEntryMap.add(inputSource)
                ++fileCount
            }
        }

        val apk = ApkModule(zipEntryMap)
        var writtenFiles = 0
        apk.writeApk(file) { _, _, _ ->
            progress = ++writtenFiles / fileCount.toFloat()
        }

        // Sign APK file
        task = context.getString(R.string.signing_apk_file).format(filename)
        progress = -1f

        val signedApkFile = context.workDir.resolve("tmp_signed.apk")
        val useUniversalSigningKey = context.getPrefValue(PrefKey.USE_UNIVERSAL_SIGNING_KEY) as Boolean
        if (useUniversalSigningKey) {
            val universalKs = context.universalKsFile
            if (!universalKs.exists()) {
                context.assets.open("patched.keystore").use { input ->
                    universalKs.outputStream().use { output ->
                        input.copyTo(output)
                    }
                }
            }
            ApkSigner.signApkUniversal(file, signedApkFile, universalKs)
        } else {
            val apkSigner = ApkSigner("UmaPatcher", "securep@ssw0rd816-n")
            apkSigner.signApk(file, signedApkFile, context.ksFile)
        }
        if (!signedApkFile.renameTo(file)) {
            log(context.getString(R.string.failed_to_move_file).format(signedApkFile.name))
            return false
        }

        // we're finally done :')
        return true
    }

    private suspend fun patchExtensions(context: Context, extractDir: File) {
        val useInternalFilesDir = context.getPrefValue(PrefKey.USE_INTERNAL_FILES_DIR) as Boolean
        if (useInternalFilesDir && ExtensionsPatcher.addInternalFilesMarker(extractDir))
            log(context.getString(R.string.internal_files_marker_added))

        if (!(context.getPrefValue(PrefKey.EXPORT_INTERNAL_DATA_PROVIDER) as Boolean)) return

        task = context.getString(R.string.patching_documents_provider)
        progress = -1f

        try {
            val providerDex = context.assets
                .open(ExtensionsPatcher.DEX_ASSET_NAME)
                .use { it.readBytes() }
            val injected = ExtensionsPatcher.patchExtractedApk(extractDir, providerDex)
            log(context.getString(
                if (injected) R.string.documents_provider_patched
                else R.string.documents_provider_already_patched
            ))
        } catch (e: CancellationException) {
            throw e
        } catch (e: Exception) {
            log(context.getString(R.string.documents_provider_patch_failed))
            logException(e)
        }
    }

    // ------------------------------------------------------------------
    // Integrity-recipe steps (see outputs/HUONG-DAN.md): the game verifies
    // its installed files at startup; the seccomp redirect in the mod lib
    // serves the pristine copies embedded here instead.
    // ------------------------------------------------------------------

    private suspend fun patchClasses6(context: Context, extractDir: File) {
        val dex = extractDir.resolve(CLASSES6_NAME)
        if (!dex.isFile) return
        try {
            val bytes = dex.readBytes()
            val crc = java.util.zip.CRC32().apply { update(bytes) }.value
            if (bytes.size.toLong() != CLASSES6_SIZE || crc != CLASSES6_ORIG_CRC) {
                log(context.getString(R.string.classes6_patch_skipped).format(crc))
                return
            }
            val patched = context.assets.open(CLASSES6_PATCHED_ASSET).use { it.readBytes() }
            val patchedCrc = java.util.zip.CRC32().apply { update(patched) }.value
            if (patchedCrc != CLASSES6_PATCHED_CRC) {
                log(context.getString(R.string.classes6_patch_skipped).format(patchedCrc))
                return
            }
            dex.writeBytes(patched)
            log(context.getString(R.string.classes6_patched))
        } catch (e: CancellationException) {
            throw e
        } catch (e: Exception) {
            log(context.getString(R.string.classes6_patch_skipped).format(0L))
            logException(e)
        }
    }

    private fun patchUnityLib(context: Context, libDir: File) {
        val unity = libDir.resolve("libunity.so")
        if (!unity.isFile) return
        try {
            val origCopy = libDir.resolve("libunity_orig.so")
            if (!origCopy.exists()) {
                unity.copyTo(origCopy, overwrite = true)
            }
            val bytes = unity.readBytes()
            // 3-site engine patch: force the frame-rate global to 60
            // (file offsets = vaddr - 0x4000 for this libunity.so layout)
            fun b(vararg v: Int) = ByteArray(v.size) { i -> v[i].toByte() }
            val site1Off = 0x533e6c
            val site2Off = 0x533f50
            val site3Off = 0x533f55
            val site1Orig = b(0xa8, 0x68, 0x00, 0xb0, 0x00, 0x1d, 0x4d, 0xb9)
            val site2Orig = b(0xa8, 0x68, 0x00, 0xb0)
            val site3Orig = b(0x1d, 0x4d, 0xbd)
            val site1New = b(0x80, 0x07, 0x80, 0x52, 0x1f, 0x20, 0x03, 0xd5)
            val site2New = b(0x88, 0x07, 0x80, 0x52)
            val site3New = b(0x01, 0x27, 0x1e)
            fun matches(off: Int, expected: ByteArray): Boolean {
                if (off + expected.size > bytes.size) return false
                for (i in expected.indices) if (bytes[off + i] != expected[i]) return false
                return true
            }
            if (matches(site1Off, site1Orig) && matches(site2Off, site2Orig) && matches(site3Off, site3Orig)) {
                site1Orig.forEachIndexed { i, _ -> bytes[site1Off + i] = site1New[i] }
                site2Orig.forEachIndexed { i, _ -> bytes[site2Off + i] = site2New[i] }
                site3Orig.forEachIndexed { i, _ -> bytes[site3Off + i] = site3New[i] }
                unity.writeBytes(bytes)
                log(context.getString(R.string.libunity_patched))
            } else {
                log(context.getString(R.string.libunity_patch_skipped))
            }
        } catch (e: CancellationException) {
            throw e
        } catch (e: Exception) {
            log(context.getString(R.string.libunity_patch_skipped))
            logException(e)
        }
    }

    private suspend fun restoreOriginalResources(context: Context, mergedApk: File) {
        val origBase = context.workDir.resolve(ORIG_BASE_COPY_NAME)
        if (!origBase.isFile || !mergedApk.isFile) return
        val tmp = context.workDir.resolve("tmp_restored.apk")
        tmp.delete()
        try {
            java.util.zip.ZipFile(origBase).use { orig ->
                fun pristine(name: String): Pair<ByteArray, Int>? {
                    val e = orig.getEntry(name) ?: return null
                    val data = orig.getInputStream(e).readBytes()
                    return data to e.method
                }
                val arsc = pristine("resources.arsc")
                val splits0 = pristine("res/xml/splits0.xml")
                if (arsc == null && splits0 == null) return

                java.util.zip.ZipFile(mergedApk).use { merged ->
                    java.io.FileOutputStream(tmp).use { fos ->
                        java.util.zip.ZipOutputStream(fos).use { zout ->
                            val entries = merged.entries().asSequence().toList()
                            // Stream entries in chunks: readBytes() on a single
                            // entry (libil2cpp is ~190MB) OOMs the app heap.
                            val buf = ByteArray(1 shl 16)
                            for (e in entries) {
                                if (e.name == "resources.arsc" || e.name == "res/xml/splits0.xml") continue
                                if (e.method == java.util.zip.ZipEntry.STORED) {
                                    // STORED needs size+crc before the entry header:
                                    // one chunked pass to measure, then a copy pass.
                                    var crc = java.util.zip.CRC32()
                                    var size = 0L
                                    merged.getInputStream(e).use { input ->
                                        while (true) {
                                            val n = input.read(buf)
                                            if (n <= 0) break
                                            crc.update(buf, 0, n)
                                            size += n
                                        }
                                    }
                                    val ze = java.util.zip.ZipEntry(e.name)
                                    ze.method = java.util.zip.ZipEntry.STORED
                                    ze.size = size
                                    ze.compressedSize = size
                                    ze.crc = crc.value
                                    zout.putNextEntry(ze)
                                    merged.getInputStream(e).use { input ->
                                        while (true) {
                                            val n = input.read(buf)
                                            if (n <= 0) break
                                            zout.write(buf, 0, n)
                                        }
                                    }
                                    zout.closeEntry()
                                }
                                else {
                                    val ze = java.util.zip.ZipEntry(e.name)
                                    zout.putNextEntry(ze)
                                    merged.getInputStream(e).use { input ->
                                        while (true) {
                                            val n = input.read(buf)
                                            if (n <= 0) break
                                            zout.write(buf, 0, n)
                                        }
                                    }
                                    zout.closeEntry()
                                }
                            }
                            fun add(name: String, src: Pair<ByteArray, Int>) {
                                val (data, method) = src
                                val ze = java.util.zip.ZipEntry(name)
                                if (method == java.util.zip.ZipEntry.STORED) {
                                    ze.method = java.util.zip.ZipEntry.STORED
                                    ze.size = data.size.toLong()
                                    ze.compressedSize = data.size.toLong()
                                    ze.crc = java.util.zip.CRC32().apply { update(data) }.value
                                }
                                zout.putNextEntry(ze)
                                zout.write(data)
                                zout.closeEntry()
                            }
                            arsc?.let { add("resources.arsc", it) }
                            splits0?.let { add("res/xml/splits0.xml", it) }
                        }
                    }
                }
            }
            if (tmp.length() <= 0) return
            if (!tmp.renameTo(mergedApk)) {
                log(context.getString(R.string.failed_to_move_file).format(tmp.name))
                return
            }
            log(context.getString(R.string.resources_restored))
        } catch (e: CancellationException) {
            throw e
        } catch (e: Exception) {
            log(context.getString(R.string.resources_restore_failed))
            logException(e)
        } finally {
            tmp.delete()
        }
    }

    private fun installPlugins(context: Context, libDir: File, isDirectInstall: Boolean = false) {
        val plugins = PluginManager.enabledPluginFiles(context)
        if (plugins.isEmpty()) return

        val installedNames = mutableListOf<String>()
        for (plugin in plugins) {
            val destName = PluginManager.prefixedName(plugin.name)
            val dest = libDir.resolve(destName)
            try {
                val success = if (isDirectInstall) {
                    RootUtils.copyGameLibrary(plugin.path, dest.path).isSuccess
                } else {
                    plugin.copyTo(dest, overwrite = true)
                    true
                }

                if (success) {
                    installedNames.add(destName)
                } else {
                    log(context.getString(R.string.failed_to_install_plugin).format(plugin.name))
                }
            } catch (_: Exception) {
                log(context.getString(R.string.failed_to_install_plugin).format(plugin.name))
            }
        }

        if (installedNames.isNotEmpty()) {
            log(context.getString(R.string.plugins_patched).format(installedNames.joinToString(", ")))
        }
    }

    private suspend fun installApks(context: Context, files: Array<File>): Boolean {
        task = context.getString(R.string.staging_app)
        progress = -1f

        val sessionParams = PackageInstaller.SessionParams(PackageInstaller.SessionParams.MODE_FULL_INSTALL)
        sessionParams.setInstallLocation(PackageInfo.INSTALL_LOCATION_AUTO)
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
            sessionParams.setInstallReason(PackageManager.INSTALL_REASON_USER)
        }

        val packageInstaller = context.packageManager.packageInstaller
        val sessionId: Int = packageInstaller.createSession(sessionParams)

        packageInstaller.openSession(sessionId).use { session ->
            try {
                var i = 0
                for (file in files) {
                    val length = file.length()
                    file.inputStream().use { input ->
                        session.openWrite("${i++}.apk", 0, length).use { output ->
                            log(context.getString(R.string.copying_file_name).format(file.name))
                            copyStreamProgress(input, output, length)
                            progress = -1f
                            session.fsync(output)
                        }
                    }
                }

                task = context.getString(R.string.installing)

                val callbackIntent = Intent(context, PackageInstallerStatusReceiver::class.java)
                val pendingIntent =
                    PendingIntent.getBroadcast(
                        context,
                        0,
                        callbackIntent,
                        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.S) {
                            PendingIntent.FLAG_MUTABLE or PendingIntent.FLAG_UPDATE_CURRENT
                        } else {
                            PendingIntent.FLAG_UPDATE_CURRENT
                        }
                    )
                session.commit(pendingIntent.intentSender)
            }
            catch (ex: Exception) {
                log(context.getString(R.string.install_failed))
                logException(ex)
                session.abandon()
                return false
            }
        }

        val success = PackageInstallerStatusReceiver.waitForInstallFinish()
        log(context.getString(
            if (success) R.string.install_completed
            else R.string.install_failed
        ))
        return success
    }

    private suspend fun installApksShizuku(context: Context, files: Array<File>): Boolean {
        if(!ShizukuState.isAvailable.value) {
            log(context.getString(R.string.shizuku_unavailable))
            return false
        }
        return ShizukuInstaller.install(context, files, this)
    }
    
    private fun moveToExternalForShizuku(context: Context, files: Array<File>): Array<File>? {
        task = context.getString(R.string.shizuku_moving_files)
        progress = -1f
        
        val externalDir = context.externalCacheDir?.resolve("shizuku") ?: run {
            log(context.getString(R.string.external_cache_unavailable))
            return null
        }
        externalDir.deleteRecursively()
        externalDir.mkdirs()

        try {
            return files.map { originalFile ->
                val destinationFile = externalDir.resolve(originalFile.name)
                originalFile.copyTo(destinationFile, overwrite = true)
                if(!destinationFile.exists()) {
                    log(context.getString(R.string.copy_file_failed, destinationFile.path))
                }
                originalFile.delete()
                destinationFile
            }.toTypedArray()
        } catch (e: Exception) {
            log(context.getString(R.string.shizuku_files_move_failed, e.message))
            logException(e)
            externalDir.deleteRecursively()
            return null
        }
    }

    private suspend fun createAndSaveXapk(context: Context, files: Array<File>): Boolean {
        task = context.getString(R.string.creating_file).format("patched.xapk")
        progress = -1f

        val xapkFile = context.workDir.resolve("patched.xapk")
        xapkFile.delete()

        val zip = ZipFile(xapkFile)
        zip.isRunInThread = true
        zip.addFiles(files.toMutableList(), ZipParameters().apply {
            compressionMethod = CompressionMethod.STORE
        })
        monitorZipProgress(zip)
        zip.close()

        val success = saveFile("patched-${System.currentTimeMillis()}.xapk", xapkFile)
        log(
            if (success) context.getString(R.string.file_saved)
            else context.getString(R.string.failed_to_save_file)
        )

        task = context.getString(R.string.cleaning_up)
        progress = -1f
        xapkFile.delete()

        return success
    }

    private suspend fun mergeAndSaveApk(context: Context, files: Array<File>, install: Boolean = false): Boolean {
        task = context.getString(R.string.merging_apks)
        progress = -1f

        val mergedApk = context.workDir.resolve("merged.apk")
        mergedApk.delete()

        var mergeResult: SplitApkMerger.Result? = null
        try {
            val logger = object : com.reandroid.apk.APKLogger {
                override fun logMessage(msg: String?) { if (!msg.isNullOrEmpty()) log(msg) }
                override fun logError(msg: String?, tr: Throwable?) {
                    if (!msg.isNullOrEmpty()) log(msg)
                    if (tr != null) logException(tr as? Exception ?: RuntimeException(tr))
                }
                override fun logVerbose(msg: String?) { }
            }

            mergeResult = SplitApkMerger.merge(files, logger)

            task = context.getString(R.string.merge_sanitizing_manifest)
            progress = -1f
            task = context.getString(R.string.merge_writing_apk)
            progress = 0f
            val totalFiles = mergeResult.merged.zipEntryMap.toArray(true).size.coerceAtLeast(1)
            var written = 0
            mergeResult.merged.writeApk(mergedApk, WriteProgress { _, _, _ ->
                progress = (++written).toFloat() / totalFiles
            })

            // ARSCLib's merge re-serializes resources.arsc and drops the
            // res/xml/splits0.xml entry; put both back byte-for-byte from the
            // pristine base apk before signing.
            task = context.getString(R.string.restoring_resources)
            progress = -1f
            restoreOriginalResources(context, mergedApk)
        } catch (ex: SplitApkMerger.MergeException) {
            log(ex.message ?: context.getString(R.string.merge_no_base))
            return false
        } catch (ex: Exception) {
            log(context.getString(R.string.merge_failed).format(ex.message ?: ex.javaClass.simpleName))
            logException(ex)
            return false
        } finally {
            mergeResult?.let { r ->
                runCatching { r.merged.close() }
                r.inputModules.forEach { runCatching { it.close() } }
            }
        }

        return try {
            task = context.getString(R.string.signing_apk_file).format(mergedApk.name)
            progress = -1f

            val signedApkFile = context.workDir.resolve("tmp_signed_merged.apk")
            val useUniversalSigningKey =
                context.getPrefValue(PrefKey.USE_UNIVERSAL_SIGNING_KEY) as Boolean
            if (useUniversalSigningKey) {
                val universalKs = context.universalKsFile
                if (!universalKs.exists()) {
                    context.assets.open("patched.keystore").use { input ->
                        universalKs.outputStream().use { output -> input.copyTo(output) }
                    }
                }
                ApkSigner.signApkUniversal(mergedApk, signedApkFile, universalKs)
            } else {
                val apkSigner = ApkSigner("UmaPatcher", "securep@ssw0rd816-n")
                apkSigner.signApk(mergedApk, signedApkFile, context.ksFile)
            }
            if (!signedApkFile.renameTo(mergedApk)) {
                log(context.getString(R.string.failed_to_move_file).format(signedApkFile.name))
                return false
            }

            // "Cài đặt thường" with merge enabled installs the merged APK;
            // the save-file method keeps writing patched-<ts>.apk.
            val success = if (install) {
                log("Installing merged apk")
                installApks(context, arrayOf(mergedApk))
            } else {
                val s = saveFile("patched-${System.currentTimeMillis()}.apk", mergedApk)
                log(
                    if (s) context.getString(R.string.file_saved)
                    else context.getString(R.string.failed_to_save_file)
                )
                s
            }
            success
        } catch (ex: Exception) {
            logException(ex)
            false
        } finally {
            task = context.getString(R.string.cleaning_up)
            progress = -1f
            mergedApk.delete()
            context.workDir.resolve("tmp_signed_merged.apk").delete()
        }
    }

    private suspend fun mergeAndInstallLegacy(context: Context, files: Array<File>): Boolean {
        task = context.getString(R.string.merging_apks)
        progress = -1f

        val mergedApk = context.workDir.resolve("merged.apk")
        mergedApk.delete()

        var mergeResult: SplitApkMerger.Result? = null
        try {
            val logger = object : com.reandroid.apk.APKLogger {
                override fun logMessage(msg: String?) { if (!msg.isNullOrEmpty()) log(msg) }
                override fun logError(msg: String?, tr: Throwable?) {
                    if (!msg.isNullOrEmpty()) log(msg)
                    if (tr != null) logException(tr as? Exception ?: RuntimeException(tr))
                }
                override fun logVerbose(msg: String?) { }
            }

            mergeResult = SplitApkMerger.merge(files, logger)

            task = context.getString(R.string.merge_sanitizing_manifest)
            progress = -1f
            task = context.getString(R.string.merge_writing_apk)
            progress = 0f
            val totalFiles = mergeResult.merged.zipEntryMap.toArray(true).size.coerceAtLeast(1)
            var written = 0
            mergeResult.merged.writeApk(mergedApk, WriteProgress { _, _, _ ->
                progress = (++written).toFloat() / totalFiles
            })

            // ARSCLib's merge re-serializes resources.arsc and drops the
            // res/xml/splits0.xml entry; put both back byte-for-byte from the
            // pristine base apk before signing.
            task = context.getString(R.string.restoring_resources)
            progress = -1f
            restoreOriginalResources(context, mergedApk)
        } catch (ex: SplitApkMerger.MergeException) {
            log(ex.message ?: context.getString(R.string.merge_no_base))
            return false
        } catch (ex: Exception) {
            log(context.getString(R.string.merge_failed).format(ex.message ?: ex.javaClass.simpleName))
            logException(ex)
            return false
        } finally {
            mergeResult?.let { r ->
                runCatching { r.merged.close() }
                r.inputModules.forEach { runCatching { it.close() } }
            }
        }

        return try {
            task = context.getString(R.string.signing_apk_file).format(mergedApk.name)
            progress = -1f

            val signedApkFile = context.workDir.resolve("tmp_signed_merged.apk")
            val useUniversalSigningKey =
                context.getPrefValue(PrefKey.USE_UNIVERSAL_SIGNING_KEY) as Boolean
            if (useUniversalSigningKey) {
                val universalKs = context.universalKsFile
                if (!universalKs.exists()) {
                    context.assets.open("patched.keystore").use { input ->
                        universalKs.outputStream().use { output -> input.copyTo(output) }
                    }
                }
                ApkSigner.signApkUniversal(mergedApk, signedApkFile, universalKs)
            } else {
                val apkSigner = ApkSigner("UmaPatcher", "securep@ssw0rd816-n")
                apkSigner.signApk(mergedApk, signedApkFile, context.ksFile)
            }
            if (!signedApkFile.renameTo(mergedApk)) {
                log(context.getString(R.string.failed_to_move_file).format(signedApkFile.name))
                return false
            }

            val launched = installLegacyOrFallback(context, mergedApk)
            log(
                if (launched) context.getString(R.string.install_completed)
                else context.getString(R.string.legacy_install_failed)
            )
            launched
        } catch (ex: Exception) {
            logException(ex)
            false
        }
    }

    private suspend fun installLegacyOrFallback(context: Context, apk: File): Boolean {
        task = context.getString(R.string.installing)
        progress = -1f

        val launched = try {
            installLegacy(apk)
        } catch (ex: Exception) {
            logException(ex)
            false
        }

        if (launched) return true

        log(context.getString(R.string.legacy_install_failed))
        return installApks(context, arrayOf(apk))
    }

    private fun getAssetDownloadUrl(assets: List<Map<String, Any>>, name: String) =
        assets.find { it["name"] as String == name }?.get("browser_download_url") as String?

    private suspend fun copyCustomSo(context: Context): String? {
        task = context.getString(R.string.copying_custom_so)
        progress = -1f

        val libsDir = context.libsDir
        if (!libsDir.exists()) libsDir.mkdir() || return null

        val modArm64Lib = context.modArm64Lib

        try {
            context.contentResolver.openInputStream(customSoUri!!).use { input ->
                if (input == null) {
                    log(context.getString(R.string.failed_to_read_custom_so))
                    return null
                }

                modArm64Lib.outputStream().use { output ->
                    input.copyTo(output)
                }
            }
            return "custom"
        } catch (ex: Exception) {
            Log.e("AppPatcher", "Exception copying custom .so", ex)
            log(context.getString(R.string.failed_to_read_custom_so))
            return null
        }
    }

    private suspend fun syncModLibs(context: Context): String? {
        task = context.getString(R.string.syncing_app_libs)

        val libsDir = context.libsDir
        if (!libsDir.exists()) libsDir.mkdir() || return null

        val currentVer = context.getPrefValue(PrefKey.APP_LIBS_VERSION) as String?
        val modRepo = context.getPrefValue(PrefKey.HACHIMI_REPO) as String

        // Try syncing the libraries
        try {
            val releases = GitHubReleases(modRepo)
            val latest = releases.fetchLatest()
            val tagName = latest["tag_name"] as String

            val arm64Lib = context.modArm64Lib

            if (tagName == currentVer && arm64Lib.exists()) {
                // Already up to date
                return tagName
            }

            val assets = (latest["assets"] as ArrayList<*>).filterIsInstance<Map<String, Any>>()
            val arm64LibUrl = URL(
                getAssetDownloadUrl(assets, MOD_ARM64_LIB_NAME) ?:
                throw RuntimeException("ARM64 lib asset not found")
            )
            val sha256Url = URL(
                getAssetDownloadUrl(assets, "sha256.json") ?:
                throw RuntimeException("SHA256 hash asset not found")
            )

            // First fetch the sha256 json
            val hashes = fetchJson(sha256Url)

            // Download the libraries to temporary files
            val workDir = context.workDir
            val arm64LibTmp = workDir.resolve(MOD_ARM64_LIB_NAME)

            log(context.getString(R.string.downloading_file).format(MOD_ARM64_LIB_NAME))
            progress = -1f
            val arm64Sha256 = bytesToHex(downloadFileAndDigestSHA256(arm64LibUrl, arm64LibTmp) {
                progress = it
            })

            // Check their hashes
            if (arm64Sha256 != hashes[MOD_ARM64_LIB_NAME]) {
                log(context.getString(R.string.corrupted_file_abort_download))
                arm64LibTmp.delete()
                throw IOException()
            }

            // Move the files to their destination
            arm64LibTmp.renameTo(arm64Lib) || throw RuntimeException("Failed to move ARM64 lib")

            // Update version string
            context.dataStore.edit { preferences ->
                preferences[PrefKey.APP_LIBS_VERSION] = tagName
            }

            log(context.getString(R.string.app_lib_updated))
            return tagName
        }
        catch (ex: Exception) {
            Log.e("AppPatcher", "Exception", ex)

            // If libraries are already downloaded then let it continue
            if (currentVer != null) {
                log(context.getString(R.string.failed_to_sync_app_libs))
                return currentVer
            }

            log(context.getString(R.string.failed_to_download_app_libs))
            return null
        }
    }

    companion object {
        fun isApkMounted(context: Context): Boolean {
            if (!RootUtils.isRootOperationAllowed(context)) return false
            val packageInfo = GameChecker.getPackageInfo(context.packageManager)!!
            val packageName = packageInfo.packageName
            val res = Shell.cmd("grep $packageName /proc/mounts").exec()
            return res.out.joinToString("").isNotEmpty()
        }

        fun unmountApk(context: Context): Boolean {
            if (!RootUtils.isRootOperationAllowed(context)) return false
            val packageInfo = GameChecker.getPackageInfo(context.packageManager)!!
            val packageName = packageInfo.packageName
            return Shell.cmd(
                "grep $packageName /proc/mounts | while read -r line; do echo ${'$'}line | cut -d \" \" -f 2 | sed \"s/apk.*/apk/\" | xargs -r umount -l; done"
            ).exec().isSuccess
        }
    }
}
