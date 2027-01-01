/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatSquareOrder
import OriginalCompactRowExtensionSources

/-! # Sharp reverse variance for any bounded smooth path -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- No differentiability at time s and no compact support are required.
The path may in particular be the difference of two evolutions. -/
def nativeSmoothHeatReverseContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T : ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (ν : ℝ → Measure M),
    nativeVarianceGeometry S a T → nativeFixedPoleHeat a T ν P →
    ∀ s c : ℝ, a < s → s < c → c < T → nativeForcingHeat S s c T P →
    ∀ (f : M →ᵇ ℝ) (u : ℝ → Sc), nativeInteriorHeat S s T u →
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s c ×ˢ (univ : Set M)) →
      (∀ x, u s x = f x) → (∃ A : ℝ, ∀ r ∈ Ioc s c, ∀ x, |u r x| ≤ A) →
      ∀ b ∈ Ioo s c,
        let G := normGradSqFun (S.family.metric b) (u b)
        Integrable G (ν b) ∧ Integrable (fun x => u b x ^ 2) (ν b) ∧
          2 * (b - s) * (∫ x, G x ∂ν b) + (∫ x, u b x ^ 2 ∂ν b) ≤ ∫ x, (f x) ^ 2 ∂ν s

/-- Apply the actual scalar family only to the initial square. -/
theorem native_smooth_heat_reverse {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSmoothHeatReverseContract S := by
  intro hS a T P ν hg hν s c hs hsc hc hP f u hu hcu h0 hA b hb G
  obtain ⟨A, ha⟩ := hA
  obtain ⟨v, hv, hcv, hv₀, hvm, B, hvb⟩ :=
    hP s ⟨le_rfl, hsc⟩ (f * f) (u s * u s) (fun x => by
      change f x * f x = u s x * u s x
      rw [h0])
  have ht : Ioo s T ⊆ Ioo a T := Ioo_subset_Ioo_left hs.le
  have hs' : s ∈ Ioo a T := ⟨hs, hsc.trans hc⟩
  have hc' : Ioo s c ⊆ Ioo s T := Ioo_subset_Ioo_right hc.le
  have hvg : nativeVarianceGeometry S s c :=
    ⟨hc'.trans (ht.trans hg.1), fun r t hr hrt htc =>
      hg.2 r t (hs.trans hr) hrt (htc.trans hc)⟩
  obtain ⟨K, hk, hR⟩ := (hg.2 s c hs hsc hc).2.2.2
  have hj (r) (hr : r ∈ Ioo s c) : ∀ x, u r x ^ 2 ≤ v r x := by
    have hj' : Icc s r ⊆ Icc s c := Icc_subset_Icc_right hr.2.le
    have hi : Ioc s r ⊆ Ioo s c := fun _ h => ⟨h.1, h.2.trans_lt hr.2⟩
    refine native_heat_square_order S hS s r T K hr.1 (hr.2.trans hc) (hg.1 hs')
      (ht.trans hg.1) hk (hg.2 s r hs hr.1 (hr.2.trans hc)).2.1
      (fun t h => hR t (hi h)) u v hu hv
      (hcu.mono (prod_mono hj' Subset.rfl)) (hcv.mono (prod_mono hj' Subset.rfl))
      ?_ A B (fun t h => ha t (Ioo_subset_Ioc_self (hi h)))
      (fun t h => hvb t (Ioo_subset_Ioc_self (hi h)))
    intro x
    rw [hv₀, sq]
    exact le_rfl
  have short (w) (hw : nativeInteriorHeat S s T w) : nativeInteriorHeat S s c w :=
    ⟨hw.1.mono (prod_mono hc' Subset.rfl), fun t h => hw.2 t (hc' h)⟩
  have hd := native_log_variance S hS s c hvg u v (short u hu) (short v hv) hj (max A 0)
    (le_max_right _ _) (fun t h x => (ha t (Ioo_subset_Ioc_self h) x).trans (le_max_left _ _))
    b hb
  have hp := mul_pos two_pos (sub_pos.mpr hb.1)
  have hbt := hc' hb
  let : IsProbabilityMeasure (ν b) := hν.1 b ⟨(hs.trans hb.1).le, hbt.2⟩
  have hi : Integrable (v b) (ν b) := by
    rw [show ⇑(v b) = ⇑(P s b (f * f)) from funext (hvm b (Ioo_subset_Ioc_self hb))]
    exact (P s b (f * f)).integrable _
  have hu' : Integrable (fun x => u b x ^ 2) (ν b) :=
    hi.mono_nonneg ((u b).contMDiff.continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (hj b hb))
  have hiG : Integrable G (ν b) := by
    apply ((hi.sub hu').div_const (2 * (b - s))).mono_nonneg
      (normGradSqFun_continuous _ (u b).contMDiff).aestronglyMeasurable
      (Eventually.of_forall fun x => metric_inner_self_nonneg _ x _)
    exact Eventually.of_forall fun x => (le_div_iff₀' hp).mpr (hd x)
  refine ⟨hiG, hu', ?_⟩
  have hle := integral_mono ((hiG.const_mul (2 * (b - s))).add hu') hi
    (fun x => le_sub_iff_add_le.mp (hd x))
  simp only [Pi.add_apply] at hle
  rw [integral_add (hiG.const_mul _) hu', integral_const_mul] at hle
  have hM : (∫ x, v b x ∂ν b) = ∫ x, f x ^ 2 ∂ν s := by
    simp_rw [hvm b (Ioo_subset_Ioc_self hb)]
    rw [hν.2 s ⟨hs.le, hs'.2⟩ b hbt (f * f)]
    simp only [sq]
    rfl
  exact hle.trans_eq hM

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_smooth_heat_reverse))

end DifferentialGeometry.PDE.RicciFlow
end
