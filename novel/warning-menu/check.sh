#!/bin/sh
set -eu
lake build Warning
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v Warning Example
lake env leanchecker -v --fresh Example
