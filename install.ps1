$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'
[Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12

& {
    $repository = 'https://github.com/zeronsh/dream'
    $home_ = if ($env:DREAM_HOME) { $env:DREAM_HOME } else { Join-Path $env:USERPROFILE '.dream' }
    $from = if ($env:DREAM_FROM) { $env:DREAM_FROM }
        elseif ($env:DREAM_VERSION) { "$repository/releases/download/$env:DREAM_VERSION" }
        else { "$repository/releases/latest/download" }
    $processor = if ($env:PROCESSOR_ARCHITEW6432) { $env:PROCESSOR_ARCHITEW6432 } else { $env:PROCESSOR_ARCHITECTURE }
    if ($processor -notin 'AMD64', 'ARM64') { throw "dream: there is no build for $processor" }

    $archive = 'dream-x86_64-windows.zip'
    $work = Join-Path ([IO.Path]::GetTempPath()) ([Guid]::NewGuid())
    New-Item -ItemType Directory $work | Out-Null
    try {
        Write-Output "fetching $archive"
        Invoke-WebRequest -UseBasicParsing "$from/$archive" -OutFile "$work\$archive"
        Invoke-WebRequest -UseBasicParsing "$from/SHA256SUMS" -OutFile "$work\SHA256SUMS"
        $wanted = Get-Content "$work\SHA256SUMS" | Where-Object { $_ -match "^([0-9a-f]{64})  $([regex]::Escape($archive))$" } | ForEach-Object { $Matches[1] }
        if (-not $wanted) { throw "dream: SHA256SUMS does not name $archive" }
        if ((Get-FileHash -Algorithm SHA256 "$work\$archive").Hash -ne $wanted) { throw "dream: $archive is damaged: its checksum is wrong" }
        Expand-Archive "$work\$archive" "$work\out"
        $bin = Join-Path $home_ 'bin'
        New-Item -ItemType Directory -Force $bin | Out-Null
        foreach ($name in 'dream.std', 'dream.std32', 'dream.fmt', 'dream.exe') {
            Remove-Item "$bin\$name.old-*" -ErrorAction SilentlyContinue
            if (Test-Path "$bin\$name") { Rename-Item "$bin\$name" "$name.old-$([Guid]::NewGuid())" }
        }
        Move-Item "$work\out\dream.exe" "$bin\dream.exe"
        Remove-Item "$bin\dream.*.old-*", "$bin\dream.std.[0-9]*", "$bin\dream.std32.[0-9]*", "$bin\dream.fmt.[0-9]*" -ErrorAction SilentlyContinue
        & "$bin\dream.exe" make-std | Out-Null
        Write-Output "installed $(& "$bin\dream.exe" --version) in $bin"
        $path = [Environment]::GetEnvironmentVariable('Path', 'User')
        if (-not $env:DREAM_KEEP_PATH -and ($path -split ';') -notcontains $bin) {
            [Environment]::SetEnvironmentVariable('Path', (@($path, $bin) | Where-Object { $_ }) -join ';', 'User')
            Write-Output "added $bin to PATH; open a new terminal"
        }
        Write-Output 'start with: dream new hello; cd hello; dream run'
    } finally {
        Remove-Item -Recurse -Force $work
    }
}
