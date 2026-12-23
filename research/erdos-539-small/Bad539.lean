/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import Cert539
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
raw_lrat invalid (include_str "e539cert/input.cnf") (include_str "e539cert/bad.lrat")
