/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalUpper
import OriginalProperLipschitzSources

/-! # From regular evaluations to the metric quotient -/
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
variable [T2Space M] [PreconnectedSpace M]
variable {X : Type*} [MetricSpace X] [CompactSpace X]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- The regular evaluations alone are given. The unit extensions are
unique by density. The quotient and the distance limits are outputs. -/
def nativeTerminalQuotientContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) : Prop :=
  Dense G → ∀ (a T B : ℝ) (W : TopologicalSpace.Opens M)
      (h : SmoothRiemannianMetric II W) (l : G → W)
      (R : ℝ → (M →ᵇ ℝ) → G → ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let e := fun s => riemannianEDistOf (S.family.metric s)
    let unit := fun s (f : M →ᵇ ℝ) => ∀ u v, edist (f u) (f v) ≤ e s u v
    nativeCommonHeatNets S G j T → a < T → 0 ≤ B → nativeTerminalMetricLimit S T W h →
    (∀ z, (l z).val = j z) →
    (∀ x y : G, riemannianEDistOf h (l x) (l y) ≤ edist (x : X) (y : X)) →
    (∀ s ∈ Ioo a T, ∀ u v, e s u v ≤ ENNReal.ofReal B) →
    (∀ s ∈ Ioo a T, ∀ z : G, ∃ L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ,
      L 1 = 1 ∧ (∀ f : M →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ L f) ∧ ∀ f, L f = R s f z) →
    (∀ z : G, ∀ b : M →ᵇ ℝ, HasCompactSupport b → tsupport (b : M → ℝ) ⊆ (W : Set M) →
      ContMDiff II 𝓘(ℝ) ∞ b → (∀ x, b x ∈ Icc (0 : ℝ) 1) → b (j z) = 1 →
      Tendsto (fun s => R s b z) (𝓝[<] T) (𝓝 1)) →
    (∀ s ∈ Ioo a T, ∀ f, unit s f →
      (∀ x : G, Tendsto (fun t => P s t f (j x)) (𝓝[<] T) (𝓝 (R s f x))) ∧
      ∀ t ∈ Ioo s T, ∀ u v, edist (P s t f u) (P s t f v) ≤ e t u v) →
    ∃ F : ℝ → (M →ᵇ ℝ) → X → ℝ,
    let Y := fun s => {g : X → ℝ | ∃ f, unit s f ∧ F s f = g}
    (∀ s f, ∀ z : G, F s f z = R s f z) ∧
    (∀ s ∈ Ioo a T, ∀ f, unit s f → LipschitzWith 1 (F s f)) ∧
    ∃ J : X → C(X, ℝ), let p := Set.rangeFactorization J
      Function.Surjective p ∧ LipschitzWith 1 p ∧ CompactSpace (Set.range J) ∧
      (∀ x y : Set.range J, ∃ γ : ℝ → Set.range J,
        LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y ∧
        ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y),
          dist (γ s) (γ t) = |s - t|) ∧
      (∀ x y, J x y = dist (p x) (p y)) ∧
      (∀ x y : G, Tendsto (fun t => e t (j x) (j y)) (𝓝[<] T) (𝓝 (edist (p x) (p y)))) ∧
      (∀ s ∈ Ioo a T, ∀ f, unit s f → ∀ x y,
        dist (F s f x) (F s f y) ≤ dist (p x) (p y)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x, ∃ (z : G) (f : M →ᵇ ℝ), unit t f ∧
        (∀ u, f u = (e t (j z) u).toReal) ∧ ∀ y, |F t f y - dist (p x) (p y)| ≤ ε) ∧
      TendstoUniformly (fun t (p : X × X) => nativeHeatGap (Y t) p.1 p.2)
        (fun w => dist (p w.1) (p w.2)) (𝓝[<] T)

/-- Take the later clock to the terminal time for each fixed unit source.
Only afterwards do the distance tests vary with their source clock. -/
theorem native_terminal_quotient {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) :
    nativeTerminalQuotientContract S G j := by
  classical
  intro hG a T B W h l R P e unit hn ha hB hm hj hi hdiam hL hb hu
  obtain ⟨hloc, hup⟩ := native_terminal_upper S T W h hm
  have one (s : ℝ) (f : M →ᵇ ℝ) : ∃ H : X → ℝ, (∀ z : G, H z = R s f z) ∧
      (s ∈ Ioo a T → unit s f → LipschitzWith 1 H) := by
    by_cases hsf : s ∈ Ioo a T ∧ unit s f
    · obtain ⟨ht, hp⟩ := hu s hsf.1 f hsf.2
      have bound (x y : G) : |R s f x - R s f y| ≤ 1 * dist (x : X) (y : X) := by
        rw [one_mul, ← Real.dist_eq]
        by_contra! hstrict
        obtain ⟨r, hr, hbad⟩ := exists_between hstrict
        apply hbad.not_ge
        have hxy : riemannianEDistOf h (l x) (l y) < ENNReal.ofReal r := by
          refine (hi x y).trans_lt ?_
          rw [edist_dist]
          exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hr)).mpr hr
        have hw := hup (l x) (l y) r hxy
        rw [hj, hj] at hw
        apply le_of_tendsto ((ht x).dist (ht y))
        filter_upwards [hw, Ioo_mem_nhdsLT hsf.1.2] with t htr hst
        have he := (hp t hst (j x) (j y)).trans_lt htr
        rw [edist_dist] at he
        exact ((ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hr)).mp he).le
      obtain ⟨F, ⟨he, hc⟩, _⟩ := native_dense_heat (Subtype.val : G → X)
        hG.denseRange_val (R s f) 1 zero_le_one bound
      refine ⟨F, he, fun _ _ => LipschitzWith.mk_one fun x y => ?_⟩
      simpa only [Real.dist_eq, one_mul] using hc x y
    refine ⟨fun z => if hz : z ∈ G then R s f ⟨z, hz⟩ else 0, ?_,
      fun hs hf => (hsf ⟨hs, hf⟩).elim⟩
    intro z
    exact dite_eq_left z.property
  choose F hF hl using one
  refine ⟨F, hF, fun s hs f => hl s f hs, ?_⟩
  refine native_physical_quotient S G j hG a T B W F P hn ha hB ?_ hdiam ?_ ?_ ?_ ?_
  · intro z
    rw [← hj]
    exact (l z).property
  · intro z
    rw [← hj]
    exact hloc (l z)
  · intro s hs z
    obtain ⟨L, h1, hpos, he⟩ := hL s hs z
    exact ⟨L, h1, hpos, fun f => (he f).trans (hF s f z).symm⟩
  · intro z b hc hw hd h01 h1
    simp_rw [hF]
    exact hb z b hc hw hd h01 h1
  intro s hs f hf
  obtain ⟨ht, hp⟩ := hu s hs f hf
  exact ⟨hl s f hs hf, fun x => (hF s f x).symm ▸ ht x, hp⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_terminal_quotient))

end DifferentialGeometry.PDE.RicciFlow
end
