#!/usr/bin/env python3
"""Prepare minimal compatibility sources without changing the pinned checkout.

The manifest and original author sources remain untouched. Lake's supported
path-package override selects a lightweight source view: patched copies,
with unchanged files and existing build artifacts linked to the pinned checkout.
No packages are fetched or upgraded.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REPAIRS = ROOT / 'scripts/dependency_repairs'


def prepare_edited_parent(source_root, target_root, relative):
    """Expand old directory links before adding a new isolated source repair."""
    source_parent, target_parent = source_root, target_root
    target_parent.mkdir(parents=True, exist_ok=True)
    for part in relative.parts[:-1]:
        source_parent /= part
        target_parent /= part
        if target_parent.is_symlink():
            if target_parent.resolve() != source_parent.resolve():
                raise RuntimeError('Unexpected source-view link: ' + str(target_parent))
            target_parent.unlink()
        target_parent.mkdir(exist_ok=True)
    target = target_root / relative
    if target.is_symlink():
        if target.resolve() != (source_root / relative).resolve():
            raise RuntimeError('Unexpected source-view link: ' + str(target))
        target.unlink()


def link_unchanged(source, target, edited):
    """Populate only the ancestors of edited files; link everything else."""
    target.mkdir(parents=True, exist_ok=True)
    for child in source.iterdir():
        if child.name == '.git':
            continue
        dest = target / child.name
        tails = [parts[1:] for parts in edited if parts[0] == child.name]
        if tails:
            if any(not tail for tail in tails):
                continue  # A separately hash-verified patched source.
            link_unchanged(child, dest, tails)
        elif dest.is_symlink():
            if dest.resolve() != child.resolve():
                raise RuntimeError('Unexpected source-view link: ' + str(dest))
        elif dest.exists():
            raise RuntimeError('Unexpected source-view file: ' + str(dest))
        else:
            dest.symlink_to(os.path.relpath(child, dest.parent), target_is_directory=child.is_dir())


def prepare():
    spec = json.loads((REPAIRS / 'manifest.json').read_text())
    dep = ROOT / '.lake/packages/DifferentialGeometry'
    mirror = ROOT / '.lake/compatibility-sources'
    revision = subprocess.check_output(['git', '-C', str(dep), 'rev-parse', 'HEAD'], text=True).strip()
    if revision != spec['revision']:
        raise RuntimeError('Unexpected DifferentialGeometry revision: ' + revision)
    for row in spec['repairs']:
        source = dep / row['path']
        if hashlib.sha256(source.read_bytes()).hexdigest() != row['original_sha256']:
            raise RuntimeError('Unexpected dependency source edits: ' + row['path'])
        prepare_edited_parent(dep, mirror, Path(row['path']))
        target = mirror / row['path']
        if target.exists():
            if hashlib.sha256(target.read_bytes()).hexdigest() == row['repaired_sha256']:
                continue
            raise RuntimeError('Unexpected compatibility-source edits: ' + str(target))
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source.read_bytes())
        subprocess.run(['patch', '--batch', '--forward', '-p1', '-i',
                        str(REPAIRS / row['patch'])], cwd=mirror, check=True,
                       capture_output=True, text=True)
        if hashlib.sha256(target.read_bytes()).hexdigest() != row['repaired_sha256']:
            raise RuntimeError('Patched source hash mismatch: ' + row['path'])
    link_unchanged(dep, mirror, [Path(row['path']).parts for row in spec['repairs']])
    overrides_file = ROOT / '.lake/package-overrides.json'
    document = (json.loads(overrides_file.read_text()) if overrides_file.exists()
                else {'version': json.loads((ROOT / 'lake-manifest.json').read_text())['version'],
                      'packages': []})
    overrides = document['packages']
    entry = {'name': 'DifferentialGeometry', 'scope': '', 'inherited': False,
             'configFile': 'lakefile.toml', 'manifestFile': 'lake-manifest.json',
             'type': 'path', 'dir': '.lake/compatibility-sources', 'copy': False}
    previous = [item for item in overrides if item['name'] == entry['name']]
    if previous and previous != [entry]:
        raise RuntimeError('An unrelated DifferentialGeometry override already exists.')
    if not previous:
        overrides.append(entry)
        overrides_file.write_text(json.dumps(document, indent=2) + '\n')
    return spec


if __name__ == '__main__':
    result = prepare()
    print(f"PASS: {len(result['repairs'])} compatibility sources prepared; pinned checkout unchanged.")
