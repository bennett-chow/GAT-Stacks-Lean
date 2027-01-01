/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkFamilyWeights
import RicciFlow.EtaSignature.TetrahedralLinkFamilyNormalForm

/-! # Matrix-tied oriented certificates for every positive odd tetrahedral link -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect

/-- The canonical actual action supplies the positive frames, generators and matrix equations.
No eta value or defect-sum conclusion is an input. -/
noncomputable def tetrahedralLinkFamilyCertificates (n : ℕ) [NeZero n] (hn : Odd n) :
    CyclicCertificates (tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyWeights n hn) :=
  uniformTorusCertificates _ (tetrahedralLinkFamilyAction_free n hn) _
    (tetrahedralLinkFamilyUnit n hn) (by push_cast; rfl)
    (exists_tetrahedralLinkFamily_torusPower n hn)

end RicciFlow.EtaSignature
