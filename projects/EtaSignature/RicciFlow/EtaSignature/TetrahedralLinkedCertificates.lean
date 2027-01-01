/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkedWeights
import RicciFlow.EtaSignature.TetrahedralLinkedNormalForm

/-! # Actual oriented cyclic certificates for the C18–T* linked action -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect

/-- Matrix-tied certificates for the actual effective action. Positive frames,
generators, and the two-plane equations are produced internally. -/
noncomputable def tetrahedralLinkedCertificates :
    CyclicCertificates tetrahedralLinkedAction tetrahedralLinkedWeights :=
  uniformTorusCertificates _ tetrahedralLinkedAction_free _
    tetrahedralLinkedUnit rfl exists_tetrahedralLinked_torusPower

end RicciFlow.EtaSignature
