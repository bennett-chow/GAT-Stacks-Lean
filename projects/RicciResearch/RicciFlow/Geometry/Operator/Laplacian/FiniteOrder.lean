/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Laplacian.FiniteRegularity

/-!
# Finite-order Laplacian compatibility import

The two finite-order Laplacian declarations now live in `FiniteRegularity`,
where the heat-kernel construction also needs them. Their existing public
names, exact signatures and proofs are preserved. This module retains the
previous import path without introducing duplicate declarations.
-/
