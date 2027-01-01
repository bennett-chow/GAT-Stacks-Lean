/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.Examples
import RicciFlow.EtaSignature.UniversalExamples
import RicciFlow.EtaSignature.Rationality
import RicciFlow.EtaSignature.ExistenceExamples
import RicciFlow.EtaSignature.RightQuaternionExamples
import RicciFlow.EtaSignature.BinaryOctahedral
import RicciFlow.EtaSignature.BinaryIcosahedral
import RicciFlow.EtaSignature.CircleProductSpectralExamples
import RicciFlow.EtaSignature.CircleProductEta
import RicciFlow.EtaSignature.UniformTorusCertificates
import RicciFlow.EtaSignature.ActionEquivalence
import RicciFlow.LinearAlgebra.Orthogonal.QuotientAction
import RicciFlow.EtaSignature.ParityLinkedExamples
import RicciFlow.EtaSignature.CentralCircleProductEta
import RicciFlow.EtaSignature.EffectiveQuotientSpectralExamples
import RicciFlow.EtaSignature.EffectiveQuotientComplexEta
import RicciFlow.EtaSignature.TetrahedralLinkedEta
import RicciFlow.EtaSignature.TetrahedralLinkFamilyEta
import RicciFlow.EtaSignature.TetrahedralLinkFamilyExamples
import RicciFlow.EtaSignature.TetrahedralLinkFamilyClosedEta
import RicciFlow.EtaSignature.TetrahedralLinkFamilyNine
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCubicLinkFreeness
import RicciFlow.LinearAlgebra.Quaternion.ParityLinkedFreeness
import RicciFlow.EtaSignature.ParityLinkedFamilyExamples

import RicciFlow.EtaSignature.OctahedralLinkedExamples
import RicciFlow.EtaSignature.QuarticLinkedExamples
import RicciFlow.EtaSignature.AlternativeLinkedExamples
import RicciFlow.EtaSignature.TetrahedralInverseLinkExamples
import RicciFlow.GroupTheory.Quotient.Abelianization
import RicciFlow.GroupTheory.Quaternion.CharacterExhaustion
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralAbelianization
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralAbelianization
import RicciFlow.GroupTheory.Quaternion.BinaryIcosahedralPerfect
import RicciFlow.NumberTheory.ZMod.Characters
import RicciFlow.GroupTheory.Quaternion.PolyhedralCharacterExhaustion
import RicciFlow.GroupTheory.Quaternion.CyclicCharacterExhaustion
import RicciFlow.NumberTheory.ZMod.CyclicQuotient
import RicciFlow.GroupTheory.Subgroup.CyclicSubdirect
import RicciFlow.GroupTheory.Quaternion.TetrahedralSubdirect
import RicciFlow.LinearAlgebra.Orthogonal.StandardMatrix
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralSubgroupAction
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralSubdirectAction
import RicciFlow.EtaSignature.TetrahedralSubdirectEta
import RicciFlow.EtaSignature.TetrahedralSubdirectSpectral
import RicciFlow.GroupTheory.Quotient.KernelTransport
import RicciFlow.GroupTheory.Quaternion.TetrahedralCyclicSubdirect
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicAction
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicProduct
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralOddTransport
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralOddSubdirect
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicFreeness
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicCoverage
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicNormalization
import RicciFlow.EtaSignature.TetrahedralOddSubdirectEta
import RicciFlow.EtaSignature.TetrahedralOddSubdirectSpectral
import RicciFlow.EtaSignature.TetrahedralCyclicProductEta
import RicciFlow.EtaSignature.TetrahedralCyclicProductSpectral
/-!
# Signature eta invariants of spherical space forms

The first accepted theorem family: the general real and reduced SO(4) adapters,
an actual free oriented lens action, rational Dedekind sums with a finite Fourier
comparison, and spectral lens-space evaluations including the even kernel.

The certified rational evaluator extends these results to actions supplied with
verified cyclic certificates, with exact lens and quaternion regressions. Every
free finite real SO(4) action admits such certificates, and its actual spectral
eta is rational. Certificate existence does not supply an algorithm on arbitrary
real matrix entries.

Faithful right quaternion actions admit the executable constant cyclic weight -1.
The cyclic and binary-dihedral families and the actual 24-Hurwitz-unit binary
tetrahedral action have exact spectral evaluations through those certificates.

Build this aggregate from the separately pinned `EtaSignatureIntegration` package.
-/
