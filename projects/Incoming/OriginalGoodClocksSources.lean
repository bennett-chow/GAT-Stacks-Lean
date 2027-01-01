/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGoodClocks
import OriginalAdjointGreenPairSources

/-! # Two physical clocks for the prescribed adjoint density -/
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

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric II M

/-- Select the clocks before choosing any compact scalar source. Require
near preservation of mass and a gradient budget for this same field. -/
def nativeAdjointGoodClocksContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (a T B K₀ d : ℝ) (ρ : ℝ → Sc), nativeFisherFamily S a T B K₀ d ρ →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ k : ∀ t, Lp ℝ 2 (μ t), (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
    let ν := fun t => nativeRowMeasure (μ t) (k t)
    (∀ t ∈ Ioo a T, IsProbabilityMeasure (ν t)) →
    ∀ b c l m α : ℝ, a < b → b < T - 3 * l / 4 → T - l / 2 < c → c < T →
    0 < l → 0 ≤ α →
    ∀ Z W, nativeAdjointDynamics g ρ b c Z W → nativeAdjointEnergySlices g ρ b c W →
    let X := fun t x => (ρ t x)⁻¹ • W (c - t) x
    let M₀ := fun t => ∫ x, ρ t x * (g t).inner x (X t x) (X t x) ∂μ t
    let G := fun t => ∫ x, ρ t x * ambientGradientSquare (g t) (X t) x ∂μ t
    let H := fun t => nativeSolitonSquare (g t) (ρ t) (T - t)
    let A := fun t => ∫ x, H t x ∂ν t
    let J := Ioc (T - 3 * l / 4) (T - l / 2)
    let θ := α + Real.sqrt (l * ∫ t in J, A t)
    (∀ᵐ t ∂volume.restrict J, Integrable (H t) (ν t)) → IntegrableOn A J →
    (∀ t ∈ J, |M₀ t - m| ≤ α) → 2 * (∫ t in J, G t) ≤ α →
    let bound := fun s => ∀ V : Vec, (∀ x, V x = W (c - s) x) →
      let F := rowAdjointDivergence (g s) (ρ s) V
      Integrable (fun x => F x ^ 2) (ν s) →
        |2 * (T - s) * (∫ x, F x ^ 2 ∂ν s) - m| ≤ 16 * θ
    ∃ s ∈ J, ∃ t ∈ J, T - s ∈ Icc (11 * l / 16) (12 * l / 16) ∧
      T - t ∈ Icc (8 * l / 16) (9 * l / 16) ∧
      l / 8 ≤ t - s ∧ T - s + (T - t) ≤ 21 * l / 16 ∧ bound s ∧ bound t

open DifferentialGeometry.Tensor0SBundle

/-- The two times are common to all subsequent tests. Their estimates
use the spatial integrability of the chosen adjoint on a full-measure set. -/
theorem native_adjoint_good_clocks {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeAdjointGoodClocksContract S := by
  intro a T B K₀ d ρ hf g μ k he ν hν b c l m α hb hb' hc' hc hl ha Z W hw hi
    X M₀ G H A J θ hS hA hm hG bound
  have hsc : T - 3 * l / 4 < c := by linarith
  have hsub : J ⊆ Ioo b c := fun _ h => ⟨hb'.trans h.1, h.2.trans_lt hc'⟩
  have htime (t) (ht : t ∈ J) : t ∈ Ioo a T :=
    ⟨hb.trans (hsub ht).1, (hsub ht).2.trans hc⟩
  have hp (t) (ht : t ∈ J) (x) := ((hf.2.1 t (htime t ht)).2 x).1.1
  have hg : IntegrableOn G J := by
    have h := (hw.2.2.2 _ ⟨hb', hsc⟩).2.2.1
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsc.le).mp h).mono_set
      (Ioc_subset_Ioc_right hc'.le)
  let good := {t | Integrable (H t) (ν t) ∧
    Integrable (fun x => ρ t x * ambientGradientSquare (g t) (X t) x) (μ t)}
  have hgood : ∀ᵐ t ∂volume.restrict J, 0 ≤ G t ∧ 0 ≤ A t ∧ t ∈ good := by
    have hi' := ae_mono (Measure.restrict_mono hsub (le_refl volume)) hi
    filter_upwards [hi', hS, ae_restrict_mem measurableSet_Ioc] with t h1 h2 ht
    refine ⟨integral_nonneg (fun x => mul_nonneg (hp t ht x).le ?_),
      integral_nonneg (fun x => tensorSq_nonneg _ _ x), h2, h1⟩
    exact MetricFiberData.inner_nonneg _ _
  have hbound (r : ℝ) (hr : r ∈ J) (h : r ∈ good)
      (hle : α + 2 * (T - r) * (G r + Real.sqrt (A r)) ≤ 16 * θ) : bound r := by
    intro V hv F hF
    have ht := htime r hr
    have hrc := (hsub hr).2
    have hcut := (hf.2.2 r c ht.1 hrc hc).2.1 (c - r)
      ⟨(sub_pos.mpr hrc).le, le_rfl⟩
    dsimp only at hcut
    rw [sub_sub_cancel] at hcut
    let Y := smoothSmul (fun y => (ρ r y)⁻¹)
      ((ρ r).contMDiff.inv₀ fun y => (hp r hr y).ne') V
    have hy : ⇑Y = X r := by
      funext x
      change (ρ r x)⁻¹ • V x = (ρ r x)⁻¹ • W (c - r) x
      rw [hv]
    have hu : ∀ x, (g r).inner x (Y x) (Y x) ≤ 1 := by
      rw [hy]
      exact (hw.2.2.2 r (hsub hr)).1
    have hei : Integrable (fun x => ρ r x * ambientGradientSquare (g r) Y x) (μ r) := by
      rw [hy]
      exact h.2
    have hd : |2 * (T - r) * (∫ x, F x ^ 2 ∂ν r) -
        ∫ x, ρ r x * (g r).inner x (Y x) (Y x) ∂μ r| ≤
        2 * (T - r) * ((∫ x, ρ r x * ambientGradientSquare (g r) Y x ∂μ r) +
          Real.sqrt (A r)) :=
      native_soliton_divergence_estimate (g r) (ρ r) (hp r hr) (k r) (he r ht) hcut.2.2
        (hν r ht) V (T - r) (sub_pos.mpr ht.2) hu hF hei h.1
    rw [hy] at hd
    exact (abs_sub_le _ (M₀ r) _).trans
      ((add_le_add hd (hm r hr)).trans ((add_comm _ _).le.trans hle))
  obtain ⟨s, hs, t, ht, hgs, hgt, h₁, h₂, hgap, hsum, es, et⟩ :=
    native_good_clocks T l α G A good hl ha hg hA hgood hG
  exact ⟨s, hs, t, ht, h₁, h₂, hgap, hsum, hbound s hs hgs es, hbound t ht hgt et⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_adjoint_good_clocks))

end DifferentialGeometry.PDE.RicciFlow
end
