/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLocalOrders
import OriginalDiscCutoffCostSources

/-! # Unweighted first derivatives through all late regular times -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- The compact comparison is local to the specified open locus.
There is no condition on the clock T or on its metric. -/
def nativeDiscInteriorFirstContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → (∀ t ∈ D.regular, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    ∀ (h : SmoothRiemannianMetric II M) (U : Set M) (s T : ℝ),
      IsOpen U → Ico s T ⊆ D.regular →
      (∀ K : Set M, IsCompact K → K ⊆ U →
        ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ t ∈ Ico s T, ∀ y ∈ K, ∀ v : TangentSpace II y,
          l * h.inner y v v ≤ (S.family.metric t).inner y v v ∧
          (S.family.metric t).inner y v v ≤ L * h.inner y v v) →
      ∀ x : M,
        let c := chartAt E x
        let H := fun r => pullbackMetricCoefficients (S.family.metric r) c.symm
        ∀ V : Set E, IsCompact V → V ⊆ c.target ∩ c.symm ⁻¹' U →
        ∀ σ ∈ Ioo s T, ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧
          ∀ t ∈ Ico σ T, ∀ z ∈ V,
            (∀ u, ‖u‖ ^ 2 ≤ R * H t z u u ∧ H t z u u ≤ R * ‖u‖ ^ 2) ∧
            ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
              |fderiv ℝ (fun p => H t p a d) z v| ≤ C

omit [SigmaCompactSpace M] in
/-- Put the entire plateau inside the comparison open set.
Each application ends at a proper clock. Only the duration cap
uses the endpoint T. -/
theorem native_disc_interior_first {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscInteriorFirstContract S := by
  intro hS hg h U s T ho hI hlocal x c H V hc hu σ hσ
  obtain ⟨O, hO, hV, hsub, hcompact⟩ :=
    exists_open_between_and_isCompact_closure hc (c.isOpen_inter_preimage_symm ho) hu
  obtain ⟨ψ, hψ, _, hsup, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hO hc.isClosed hV
  have hi (z) (_ : z ∈ closure O) (hz : ψ z ≠ 0) : closure O ∈ 𝓝 z := by
    have hm : z ∈ O := hsup ▸ (show z ∈ Function.support ψ from hz)
    exact mem_of_superset (hO.mem_nhds hm) subset_closure
  have hloc : closure O ⊆ c.target := hsub.trans inter_subset_left
  have hK := hcompact.image_of_continuousOn (c.continuousOn_symm.mono hloc)
  obtain ⟨l, L, hl, hL, horder⟩ := hlocal _ hK (image_subset_iff.mpr
    (hsub.trans inter_subset_right))
  obtain ⟨R, hr, hR⟩ := native_disc_local_orders h x _ l L hcompact hloc hl hL
  have hst := hσ.1.trans hσ.2
  obtain ⟨C, hc₀, hC⟩ := native_disc_first_estimate S hS hg x _ ψ R (T - s)
    hcompact hloc (fun y _ => hψ.contDiffAt) hi hr (sub_nonneg.mpr hst.le)
  have hdelay := sub_pos.mpr hσ.1
  refine ⟨R, C / (σ - s), hr, div_nonneg hc₀ hdelay.le, ?_⟩
  intro t ht z hz
  have hmem : t ∈ Ico s T := ⟨hσ.1.le.trans ht.1, ht.2⟩
  have hclip : Icc s t ⊆ Ico s T := fun _ h' => ⟨h'.1, h'.2.trans_lt ht.2⟩
  have hz' := subset_closure (hV hz)
  refine ⟨hR _ (horder t hmem) z hz', ?_⟩
  intro a d v ha hd hv
  have h₁ := hC s t hmem.1 (sub_le_sub_right ht.2.le s) (hclip.trans hI)
    (fun r h' => hR _ (horder r (hclip h'))) z hz' a d v ha hd hv
  rw [(hone z).mp hz, mul_one, abs_mul, abs_of_nonneg (sub_nonneg.mpr hmem.1)] at h₁
  apply (le_div_iff₀ hdelay).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.1 s) (abs_nonneg _)).trans h₁

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_interior_first))

end DifferentialGeometry.PDE.RicciFlow
end
