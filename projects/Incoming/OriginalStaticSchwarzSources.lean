/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeStaticSchwarz
import OriginalDirectionalMaximumSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Fixed-class metric estimates from the Ricci product -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation
variable [CompactSpace M] [ConnectedSpace M]

open ComplexManifold
variable [T2Space M]

/-- The reference h supplies units. The closed background θ
supplies the target geometry and the source Ricci comparison. -/
def nativeRicciMetricContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2), IsReal11 h → (∀ y, PosAt h y) →
    ∀ (ht : IsReal11 θ) (htp : ∀ y, PosAt θ y),
    DifferentialForm.exteriorDerivative θ = 0 →
    let q := metricOfPositiveReal11Form JJ θ canonicalRealTangentJ_sq ht htp
    ∀ K S : ℝ, 0 ≤ K → 0 ≤ S →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : C^∞⟮II, M; ℝ⟯),
      let Ω := θ + manifoldDdc JJ u u.contMDiff
      ∀ (ho : IsReal11 Ω) (hop : ∀ y, PosAt Ω y),
      let g := metricOfPositiveReal11Form JJ Ω canonicalRealTangentJ_sq ho hop
      (∀ y, volumeRatio Ω h y ≤ S) → nativeRicciPair g q K →
      (∀ y z, u y - u z ≤ C) ∧ ∀ (y : M) (v : TangentSpace II y),
        θ y ![v, JJ y v] ≤ C * Ω y ![v, JJ y v] ∧
        Ω y ![v, JJ y v] ≤ C * θ y ![v, JJ y v]

variable [Nontrivial E]

omit [Nontrivial E] [CompactSpace M] [ConnectedSpace M] [T2Space M] in
private theorem static_metric (θ : DifferentialForm II M 2)
    (ht : IsReal11 θ) (htp : ∀ y, PosAt θ y) (hc : DifferentialForm.exteriorDerivative θ = 0) :
    let q := metricOfPositiveReal11Form JJ θ canonicalRealTangentJ_sq ht htp
    SchwarzPotential.IsKahler q ∧ canonicalFundamentalForm q = θ := by
  intro q
  have hq : CanonicalKahler.Hermitian q :=
    metricOfPositiveReal11Form_J_isometry JJ θ canonicalRealTangentJ_sq ht htp
  have he : canonicalFundamentalForm q = θ :=
    (canonicalFundamentalForm_unique q hq θ
      (metricOfPositiveReal11Form_inverse_form JJ θ canonicalRealTangentJ_sq ht htp)).symm
  exact ⟨⟨hq, he.symm ▸ hc⟩, he⟩

/-- The potential decomposition gives the Laplacian inequality
with the same normalization as the holomorphic energy. -/
theorem native_ricci_ellipticity : nativeRicciMetricContract (E := E) (M := M) := by
  intro h θ hh hhp ht htp hc q K S hk hs
  obtain ⟨hq, _⟩ := static_metric θ ht htp hc
  obtain ⟨P, A, hp, ha, hsch⟩ := native_static_schwarz q K hq hk
  obtain ⟨C, hC, hbound⟩ := native_fixed_ellipticity h θ hh hhp ht htp P A S hp ha hs
  refine ⟨C, hC, ?_⟩
  intro u Ω ho hop g hS hr
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  obtain ⟨hg, he⟩ := static_metric Ω ho hop hclosed
  have hpot : SchwarzPotential.Potential g θ u := by
    refine ⟨canonicalDC u, canonicalDC_apply u, ?_⟩
    rw [he]
    unfold Ω manifoldDdc
    rw [eq_manifoldDc_of_apply JJ u.contMDiff (canonicalDC_apply u)]
  have hqv (y : M) (v : TangentSpace II y) : q.inner y v v = θ y ![v, JJ y v] :=
    metricOfPositiveReal11Form_inner JJ θ canonicalRealTangentJ_sq ht htp y v v
  have hgv (y : M) (v : TangentSpace II y) : g.inner y v v = Ω y ![v, JJ y v] :=
    metricOfPositiveReal11Form_inner JJ Ω canonicalRealTangentJ_sq ho hop y v v
  have hΔ (y : M) : ΔG g u y ≤ 2 * (Module.finrank ℂ E : ℝ) -
      2 * CurvedMapEnergy.energy g q id y := by
    have htr := SchwarzPotential.energy_mul_le_complexTrace g q id θ ht 1 y (by
      intro v
      simp only [SchwarzPotential.pullbackValue, id_eq, mfderiv_id, one_mul,
        ContinuousLinearMap.id_apply]
      exact (hqv y v).le)
    rw [SchwarzPotential.differentialContract.2.2 g θ u hg ht hpot y]
    rw [one_mul] at htr
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left htr (by norm_num)) _
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    u.contMDiff.continuous.continuousOn
  have hm (y : M) : u b ≤ u y := hb (mem_univ y)
  obtain ⟨hu, hratio⟩ := hbound u (u b) hm ⟨b, rfl⟩ ho hop hS (by
    intro y v
    rw [← hqv y v, ← hgv y v]
    exact hsch g u (u b) hg hr hm hΔ y v)
  exact ⟨fun y z => (sub_le_sub_left (hm z) (u y)).trans (hu y), hratio⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_ricci_ellipticity))

end DifferentialGeometry.PDE.RicciFlow
end
