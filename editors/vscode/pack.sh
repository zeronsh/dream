#!/bin/sh
set -e
cd "$(dirname "$0")"
out=${1:-dream.vsix}
case $out in /*) ;; *) out=$PWD/$out ;; esac
value() { sed -n "s/^  \"$1\": \"\(.*\)\",*$/\1/p" package.json; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/extension/syntaxes"
cp package.json language-configuration.json extension.js client.js "$work/extension"
cp syntaxes/dream.tmLanguage.json "$work/extension/syntaxes"
cat > "$work/[Content_Types].xml" <<XML
<?xml version="1.0" encoding="utf-8"?>
<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types"><Default Extension=".json" ContentType="application/json"/><Default Extension=".js" ContentType="application/javascript"/><Default Extension=".vsixmanifest" ContentType="text/xml"/></Types>
XML
cat > "$work/extension.vsixmanifest" <<XML
<?xml version="1.0" encoding="utf-8"?>
<PackageManifest Version="2.0.0" xmlns="http://schemas.microsoft.com/developer/vsx-schema/2011">
  <Metadata>
    <Identity Language="en-US" Id="$(value name)" Version="$(value version)" Publisher="$(value publisher)"/>
    <DisplayName>$(value displayName)</DisplayName>
    <Description xml:space="preserve">$(value description)</Description>
    <Categories>Programming Languages,Formatters</Categories>
    <GalleryFlags>Public</GalleryFlags>
    <Properties><Property Id="Microsoft.VisualStudio.Code.Engine" Value="^1.80.0"/></Properties>
  </Metadata>
  <Installation><InstallationTarget Id="Microsoft.VisualStudio.Code"/></Installation>
  <Dependencies/>
  <Assets><Asset Type="Microsoft.VisualStudio.Code.Manifest" Path="extension/package.json" Addressable="true"/></Assets>
</PackageManifest>
XML
rm -f "$out"
(cd "$work" && zip -q -X -r "$out" "[Content_Types].xml" extension.vsixmanifest extension)
echo "$out"
