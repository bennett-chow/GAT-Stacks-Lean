/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCenteredHeatPath
import OriginalDualContractionSources

/-! # A compact transverse source with all later errors -/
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

/-- Centered caloric path on the original carrier, with individual
bounds through all proper times and one uniform error after c. -/
def nativeTransversePath {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (ν : ℝ → Measure M)
    (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (T l ε : ℝ) (u : ℝ → Sc) : Prop :=
  let g := S.family.metric
  ∃ s ∈ Ioc (T - 3 * l / 4) (T - l / 2), s < T - l / 2 ∧
    ∃ (φ : Sc) (f : M →ᵇ ℝ) (v : ℝ → Sc), HasCompactSupport φ ∧
      (∀ x, f x = φ x) ∧ nativeInteriorHeat S s T v ∧
      (∀ t ∈ Ioo s T, (∫ x, v t x ∂ν t) = 0 ∧
        ∀ x, v t x = P s t f x - (∫ y, f y ∂ν s) ∧ |v t x| ≤ 2 * ‖f‖) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioo (T - l / 2) T, ∀ x, normGradSqFun (g t) (v t) x ≤ L ^ 2) ∧
      ∀ t ∈ Ico (T - l / 4) T,
        let R := fun x => gradFun (g t) (v t) x -
          ComplexManifold.canonicalRealTangentJ x (gradFun (g t) (u t) x)
        let E₀ := fun x => (g t).inner x (R x) (R x)
        Integrable E₀ (ν t) ∧ (∫ x, E₀ x ∂ν t) ≤ ε

/-- The error depends on the actual pole and terminal longitudinal energy.
It is the same at every later proper observation clock. -/
def nativeTransversePathContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ,
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ {X : Type*} [MetricSpace X] (G : Set X) (j : G → M)
      (k : ∀ t, X → Lp ℝ 2 (μ t)) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    (∀ s ∈ Ico a T, nativeRegularClock S G j s T (k s) ∧
      ∀ e ∈ Ioo s T, nativeForcingSlab S s e T ∧ nativeForcingHeat S s e T P) →
    ∀ z : X, let ν := fun t => nativeRowMeasure (μ t) (k t z)
    nativeFixedPoleHeat a T ν P →
    ∀ ρ, nativeFisherFamily S a T B K₀ d ρ → (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t z) →
    ∀ r l : ℝ, r ∈ Ioo a T → 0 < l → l < (T - r) / 4 →
    ∀ u, nativeInteriorHeat S r T u →
    (∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Ioo r T, ∀ x, |u t x| ≤ N) →
    (∀ t ∈ Ioo r T, ∀ x, normGradSqFun (g t) (u t) x ≤ 1) →
    let c := T - l / 4
    let m := ∫ x, normGradSqFun (g c) (u c) x ∂ν c
    let J := Ioc (T - 3 * l / 4) (T - l / 2)
    let H := fun w => nativeSolitonSquare (g w) (ρ w) (T - w)
    let A := fun w => ∫ x, H w x ∂ν w
    (∀ᵐ t ∂volume.restrict J, Integrable (H t) (ν t)) → IntegrableOn A J →
    ∀ η : ℝ, 0 < η →
      nativeTransversePath S ν P T l (4 * η + 168 * (1 - m + Real.sqrt (l * ∫ w in J, A w))) u

open private interior_coarse from OriginalLogVarianceSources
open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

private lemma gradient_tail {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {s b T : ℝ} (hg : nativeVarianceGeometry S s T) (hs : s < b)
    {v : ℝ → Sc} (hv : nativeInteriorHeat S s T v)
    {N : ℝ} (hn : 0 ≤ N) (hN : ∀ w ∈ Ioo s T, ∀ x, |v w x| ≤ N) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioo b T, ∀ x, normGradSqFun (S.family.metric t) (v t) x ≤ L ^ 2 := by
  obtain ⟨a, hsa, hab⟩ := exists_between hs
  have hd : 0 < 2 * (b - a) := mul_pos two_pos (sub_pos.mpr hab)
  refine ⟨Real.sqrt (N ^ 2 / (2 * (b - a))), Real.sqrt_nonneg _, ?_⟩
  intro t ht x
  obtain ⟨e, hte, he⟩ := exists_between ht.2
  have hat := hab.trans ht.1
  obtain ⟨_, _, h⟩ := interior_coarse S hS hg hv hn hN (a := a) (t := t) (b := e)
    ⟨hsa, hat⟩ ⟨hs.trans ht.1, hte⟩ he
  have hx := (h t ⟨hat, le_rfl⟩ x).2
  have hp : 0 ≤ normGradSqFun (S.family.metric t) (v t) x :=
    metric_inner_self_nonneg (S.family.metric t) x _
  rw [Real.sq_sqrt (div_nonneg (sq_nonneg _) hd.le), le_div_iff₀ hd]
  linarith only [hx, sq_nonneg (v t x), mul_le_mul_of_nonneg_right ht.1.le hp]

/-- Realize the trial by the proper clock solution, center it once, and
propagate its error from the quarter lag through all later proper times. -/
theorem native_transverse_path {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTransversePathContract S := by
  intro hS a T B K₀ d g μ X _ G j k P hp z ν hν ρ hf he r l hr hl hlr u hu hN hq
    c m J H A hH hA η hη
  have hb : r < T - l := by linarith only [hl, hlr]
  have hb' : T - l < T - 3 * l / 4 := by linarith only [hl]
  have hbc : T - l < c := by unfold c; linarith only [hl]
  have hdc : T - l / 2 < c := by unfold c; linarith only [hl]
  have hc : c < T := by unfold c; linarith only [hl]
  have hg := (hp a ⟨le_rfl, hr.1.trans hr.2⟩).1.2.2.1
  obtain ⟨s, hs, _, _, hlag, _, _, htrial⟩ :=
    native_transverse_source S hS a T B K₀ d hg (fun w => k w z) ρ P hf he hν
      (fun w h e h' => ((hp w ⟨h.1.le, h.2⟩).2 e h').2)
      r (T - l) c hr.1 hb hbc hc u hu hN hq l hl hb' hdc hH hA
  have has := hr.1.trans (hb.trans (hb'.trans hs.1))
  have hsd : s < T - l / 2 := by linarith only [hl, hlag.1]
  have hsc := hsd.trans hdc
  have hsT := hsc.trans hc
  obtain ⟨φ, f, hφ, hff, w, hw, hie, hle⟩ := htrial η hη
  have hd : ⇑f = ⇑φ := funext hff
  have hfc : HasCompactSupport f := hd.symm ▸ hφ
  have hfs : ContMDiff II 𝓘(ℝ) ∞ f := hd.symm ▸ φ.contMDiff
  obtain ⟨hclock, hprop⟩ := hp s ⟨has.le, hsT⟩
  obtain ⟨U, hU⟩ := native_compact_hessian_action S hS a s T has.le G j (k s) hclock P hprop
  obtain ⟨hu', _, _, hmatch, _⟩ := hU f hfc hfs
  obtain ⟨v, hv, hv'⟩ :=
    native_centered_heat_path S a s T has.le hsT ν P hν f (U f) hu' hmatch
  have hbound (t) (ht : t ∈ Ioo s T) (x) := ((hv' t ht).2 x).2.1
  have hn := mul_nonneg zero_le_two (norm_nonneg f)
  obtain ⟨L, hL, hgL⟩ := gradient_tail S hS hclock.2.2.1 hsd hv hn hbound
  refine ⟨s, hs, hsd, φ, f, v, hφ, hff, hv, fun t ht =>
    ⟨(hv' t ht).1, fun x => ⟨((hv' t ht).2 x).1, hbound t ht x⟩⟩, ⟨L, hL, hgL⟩, ?_⟩
  have hw' : U f c = w := by
    apply ContMDiffMap.ext
    intro x
    exact (hmatch c ⟨hsc, hc⟩ x).1.trans (hw x).symm
  have hvw (x) : gradFun (g c) (v c) x = gradFun (g c) w x := by
    rw [← hw']
    exact ((hv' c ⟨hsc, hc⟩).2 x).2.2
  let R := fun t x => gradFun (g t) (v t) x -
    ComplexManifold.canonicalRealTangentJ x (gradFun (g t) (u t) x)
  let Q := fun t x => (g t).inner x (R t x) (R t x)
  let F := fun t x => ρ t x * Q t x
  have hinit : Integrable (F c) (μ c) ∧ (∫ x, F c x ∂μ c) ≤
      4 * η + 168 * (1 - m + Real.sqrt (l * ∫ w in J, A w)) := by
    simp only [F, Q, R, hvw]
    exact ⟨hie, hle⟩
  intro t ht
  have hrt := hb.trans (hbc.trans_le ht.1)
  have hta : t ∈ Ioo a T := ⟨hr.1.trans hrt, ht.2⟩
  have hpos (x) := ((hf.2.1 t hta).2 x).1.1
  have hweight := fisher_reweight (μ t) (k t z) (he t hta) hpos (Q t)
  have hfinal : Integrable (F t) (μ t) ∧ (∫ x, F t x ∂μ t) ≤ ∫ x, F c x ∂μ c := by
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact ⟨hinit.1, le_rfl⟩
    exact native_transverse_contraction S hS a T B K₀ d hg ρ hf r s
      (T - l / 2) c t hr.1 (by linarith only [hb, hl]) has hsd hdc h ht.2 u v hu hv
      hN ⟨_, hn, hbound⟩ 1 L zero_le_one hL (fun y hy x =>
        (hq y ⟨(show r < T - l / 2 by linarith only [hb, hl]).trans hy.1,
          hy.2.trans_lt ht.2⟩ x).trans (by norm_num))
      (fun y hy => hgL y ⟨hy.1, hy.2.trans_lt ht.2⟩) hinit.1
  exact ⟨hweight.1.mpr hfinal.1, hweight.2.le.trans (hfinal.2.trans hinit.2)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_transverse_path))

end DifferentialGeometry.PDE.RicciFlow
end
