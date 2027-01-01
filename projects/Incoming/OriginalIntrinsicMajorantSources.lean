/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntrinsicMajorant
import OriginalTerminalUpperSources

/-! # Physical heat on the intrinsic completion before the quotient -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- No projection or convergence of proper distances is an input.
The same P supplies both sharp propagation and coherence. -/
def nativeIntrinsicRowsContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) : Prop :=
  IsSolutionOn S → Dense G →
    ∀ (α a T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W)
      (l : G → W) (A : ℝ → ℝ → ℝ) (K : ℝ → ℝ),
    α < a → a < T → nativeVarianceGeometry S α T → nativeScalarSmoothing S a T A K →
    (∀ z, (l z).val = j z) → nativeTerminalMetricLimit S T W h →
    (∀ x y : G, riemannianEDistOf h (l x) (l y) ≤ edist (x : X) (y : X)) →
    let μ := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric r)
    (∀ s ∈ Ioo a T, ∀ᵐ x ∂μ s, x ∈ (W : Set M)) →
    (∀ s ∈ Ioo a T, ∃ c ∈ Ioo s T, nativeOpenLogSlab S W c (c - s)) →
    ∃ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (F : ℝ → G → (M →ᵇ ℝ) → ℝ)
        (k : ∀ r, X → Lp ℝ 2 (μ r)),
      (∀ s ∈ Ico a T, nativeRegularClock S G j s T (k s) ∧
        CanonicalKahlerPotential.IsKahler (S.family.metric s) ∧
        nativeHeatRowFamily (μ s) (Subtype.val : G → X) (K s) (T - s) (F s) (k s) ∧
        (∀ y f, Tendsto (fun t => P s t f (j y)) (𝓝[<] T) (𝓝 (F s y f))) ∧
        ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) ∧
      (∀ s ∈ Ico a T, ∀ z, ∃ L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ,
        nativeHeatFunctional (μ s) (K s) L ∧ ∀ f, L f = F s z f) ∧
      (∀ s ∈ Ioo a T, ∀ f : M →ᵇ ℝ,
        (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf (S.family.metric s) x y) →
        ∀ t ∈ Ioo s T, ∀ x y, edist (P s t f x) (P s t f y) ≤
          riemannianEDistOf (S.family.metric t) x y) ∧
      ∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
        nativeFixedPoleHeat a T ν P ∧
          ∀ r ∈ Ico a T, ν r ≪ μ r ∧ ν r ≤ ENNReal.ofReal (K r) • μ r ∧
            ∀ f : M → ℝ, Integrable f (μ r) →
              Integrable f (ν r) ∧ (∫ x, f x ∂ν r) = nativeRowEval (μ r) (k r) f z

open private proper_clock from OriginalScalarPathsSources
local notation "II" => 𝓘(ℝ, E)

/-- Use a convergent bound before constructing any quotient. Retain the
chosen scalar paths through all regular evaluations and the row identity. -/
theorem native_intrinsic_rows {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) : nativeIntrinsicRowsContract S G j := by
  classical
  intro hS hG α a T W h l A K hα hat hg hsm hl hm hi μ hW ho
  have hj (z : G) : j z ∈ (W : Set M) := by
    rw [← hl]
    exact (l z).property
  have hc (s) (hs : s ∈ Ico a T) := proper_clock S hg (hα.trans_le hs.1) hs.2
  have hsl := fun s hs => (hc s hs).2.2.2.2
  have hμ : ∀ s ∈ Ico a T, IsFiniteMeasure (μ s) := fun s hs => (hc s hs).2.2.2.1
  have hK : ∀ᶠ r in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (S.family.metric r) := by
    filter_upwards [Ioo_mem_nhdsLT hat] with r hr
    exact (hc r ⟨hr.1.le, hr.2⟩).2.2.1
  obtain ⟨P, hP⟩ := native_scalar_paths S hS a T A K hsl hsm
  obtain ⟨hforce, hcomp, hlin⟩ := native_proper_heat_operators S a T P hS hsl
    (fun s hs f => (hP s hs f).1)
  have one : ∀ s ∈ Ico a T, ∃ F : G → (M →ᵇ ℝ) → ℝ,
      (∀ y f, Tendsto (fun r => P s r f (j y)) (𝓝[<] T) (𝓝 (F y f))) ∧
      (∃! k, nativeHeatRowFamily (μ s) (Subtype.val : G → X) (K s) (T - s) F k) ∧
      (∀ z, ∃ L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ,
        nativeHeatFunctional (μ s) (K s) L ∧ ∀ f, L f = F z f) ∧
      (a < s → ∀ f : M →ᵇ ℝ,
        (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf (S.family.metric s) x y) →
        ∀ t ∈ Ioo s T, ∀ x y, edist (P s t f x) (P s t f y) ≤
          riemannianEDistOf (S.family.metric t) x y) ∧
      ∀ k, nativeHeatRowFamily (μ s) (Subtype.val : G → X) (K s) (T - s) F k →
        nativeRegularClock S G j s T k := by
    intro s hs
    have hv := (hc s hs).2.1
    choose! L he h1 hpos hb using hlin s hs
    choose u hu he' hui using fun f => (hP s hs f).2.2
    have hL : ∀ r ∈ Ioo s T, ∀ x, nativeHeatFunctional (μ s) (A s r) (L r x) := by
      intro r hr x
      have hr' : r ∈ Ico s T := ⟨hr.1.le, hr.2⟩
      refine ⟨h1 r hr' x, fun f hf => ⟨hpos r hr' x f hf, ?_⟩⟩
      rw [he r hr' x f]
      exact (hP s hs f).2.1 hf r hr x
    have huL (f) (r) (hr : r ∈ Ioo s T) (x) : u f r x = L r x f :=
      (he' f r hr x).trans (he r ⟨hr.1.le, hr.2⟩ x f).symm
    have limits (y : G) (f : M →ᵇ ℝ) :
        ∃ l, Tendsto (fun r => u f r (j y)) (𝓝[<] T) (𝓝 l) := by
      refine native_regular_heat_limit S hS s T W h hs.2 hv hK hm (u f) (hu f)
        ‖f‖ (norm_nonneg f) ?_ ⟨j y, hj y⟩
      intro r hr x
      rw [huL f r hr x]
      exact hb r ⟨hr.1.le, hr.2⟩ x f
    choose F hF using limits
    refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
    · intro y f
      apply (hF y f).congr'
      filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
      exact he' f r hr (j y)
    · refine native_regular_to_rows S j (Subtype.val : G → X) hS hG.denseRange_val
        s T hs.2 hv (hμ s hs) (A s) (K s) (hsm s hs).1 (hsm s hs).2.1 ?_
        L u hL hu huL F hF
      intro x y
      have hd := hi x y
      rw [edist_dist] at hd
      obtain ⟨w, hw, hew⟩ := native_intrinsic_majorant S T W h hm (l x) (l y)
        (dist (x : X) (y : X)) dist_nonneg hd
      rw [hl, hl] at hew
      exact ⟨w, _, hw, le_rfl, hew⟩
    · intro z
      refine native_heat_limit (μ s) T (A s) (K s) (hsm s hs).1
        (fun r => L r (j z)) ?_ (F z) ?_
      · filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
        exact hL r hr _
      intro f
      apply (hF z f).congr'
      filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
      exact huL f r hr _
    · intro has f hf t ht x y
      have hs' : s ∈ Ioo a T := ⟨has, hs.2⟩
      have hprop := native_proper_lipschitz S hS s T hs.2 (hc s hs).1 hv
        (fun b h' => (hsl s hs b h').2 s ⟨le_rfl, h'.1⟩) (hμ s hs) W
        (hW s hs') (ho s hs') (A s) L u
        (fun r hr => ⟨(hsm s hs).2.1 r hr, hL r hr⟩) hu huL (fun g _ => hui g) f hf t ht
      have ht' : t ∈ Ico s T := ⟨ht.1.le, ht.2⟩
      rw [← he t ht' x f, ← he t ht' y f]
      exact hprop.2 x y
    · intro k hk
      exact ⟨hs.2, (hc s hs).1, hv, fun b h' => (hsl s hs b h').2 s ⟨le_rfl, h'.1⟩,
        hμ s hs, A s, L, u, fun r hr => ⟨(hsm s hs).2.1 r hr, hL r hr⟩, hu, huL,
        fun f _ => hui f, F, K s, hF, hk⟩
  choose! F hlim hk hpos hprop hclock using one
  obtain ⟨k, hrow, hall⟩ := native_terminal_clock_rows S j (Subtype.val : G → X)
    hG.denseRange_val a T hat hμ K F P hk hlim hcomp
  exact ⟨P, F, k, fun s hs =>
    ⟨hclock s hs (k s) (hrow s hs), (hc s hs).2.2.1, hrow s hs, hlim s hs,
      fun b hb => ⟨hsl s hs b hb, hforce s hs b hb⟩⟩, hpos,
    fun s hs => hprop s ⟨hs.1.le, hs.2⟩ hs.1, hall⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_intrinsic_rows))

end DifferentialGeometry.PDE.RicciFlow
end
