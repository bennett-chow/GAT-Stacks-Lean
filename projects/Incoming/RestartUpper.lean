/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RestartUpperInputs
import OpenUpper
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # Upper bound for the same marked lift and full outgoing metric -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮II, G; ℝ⟯

variable {V : Type} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]

omit [SigmaCompactSpace G] [SigmaCompactSpace V] in
/-- Each path on the lifted open is a competitor for the full metric.
Use finiteness on the source before converting extended distances. -/
theorem forward_distance_le (j : G → V) (hj : nativeDiscPointForward E j)
    (k : SmoothRiemannianMetric II G) (g : SmoothRiemannianMetric II V)
    (hk : nativeDiscPointIsometry k g j) (x y : G) :
    (riemannianEDistOf g (j x) (j y)).toReal ≤ (riemannianEDistOf k x y).toReal := by
  apply ENNReal.toReal_mono (riemannianEDistOf_ne_top k x y)
  obtain ⟨_, D, e, _, he⟩ := hj
  let f : G ≃ₘ⟮II, II⟯ D :=
    ⟨e.toEquiv, SchwarzPotential.contMDiff_real_of_complex e.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex e.symm.contMDiff⟩
  rw [show j = (Subtype.val : D → V) ∘ f from (funext he).symm] at hk ⊢
  have ek : k = Diffeomorph.pullbackMetricCross (g.restrictOpen D) f := by
    apply SmoothRiemannianMetric.ext_inner
    intro p u v
    rw [hk, Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      mfderiv_comp p (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
        (f.contMDiff.mdifferentiableAt (by decide)), mfderiv_subtype_val]
    rfl
  rw [ek, riemannianEDistOf_pullbackMetricCross]
  exact riemannianEDistOf_le_restrictOpen g D (f x) (f y)

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

omit [ConnectedSpace G] in
/-- Insert the incoming metric and descended potential at zero only.
All positive clocks keep the original metric and potential. -/
theorem restart_trace (j : G → V) (hj : nativeDiscPointForward E j)
    {T : ℝ} (hT : 0 < T) {A χ : DifferentialForm II V 2} {μ : Measure V}
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V}
    (sol : PositiveSolution T A χ μ φ g)
    (g₀ h : SmoothRiemannianMetric II G) (U : G → ℝ) (hU : ContMDiff II 𝓘(ℝ) ∞ U)
    (hg₀ : CanonicalKahler.Hermitian g₀)
    (eq₀ : canonicalFundamentalForm g₀ =
      DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj.1) A +
      manifoldDdc J U hU)
    (init : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : G, |φ t (j x) - U x| ≤ ε t)
    (cap : ∀ K : Set G, IsCompact K → ∃ L : ℝ, 0 < L ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ v : TangentSpace II x,
        let w := mfderiv II II j x v
        (g t).inner (j x) w w ≤ L * h.inner x v v) :
    let cj := SchwarzPotential.contMDiff_real_of_complex hj.1
    ∃ (k : ℝ → SmoothRiemannianMetric II G) (f : ℝ → Sc),
      k 0 = g₀ ∧ (∀ x, f 0 x = U x) ∧
      (∀ t ≠ 0, nativeDiscPointIsometry (k t) (g t) j ∧ ∀ x, f t x = φ t (j x)) ∧
      OpenScalarTrace k h (DifferentialForm.pullback j cj A)
        (DifferentialForm.pullback j cj χ) f := by
  intro cj
  obtain ⟨q, hq, _⟩ := native_disc_marking_pointtransport E j hj g
  let p : ℝ → Sc := fun t => ⟨φ t ∘ j, (φ t).contMDiff.comp cj⟩
  let k := Function.update q 0 g₀
  let f := Function.update p 0 (⟨U, hU⟩ : Sc)
  have ke : k 0 = g₀ := Function.update_self ..
  have fe : f 0 = (⟨U, hU⟩ : Sc) := Function.update_self ..
  have kn (t : ℝ) (ht : t ≠ 0) : k t = q t := Function.update_of_ne ht ..
  have fn (t : ℝ) (ht : t ≠ 0) : f t = p t := Function.update_of_ne ht ..
  refine ⟨k, f, ke, fun x => by rw [fe]; rfl, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [kn t ht, fn t ht]
    exact ⟨hq t, fun _ => rfl⟩
  · filter_upwards [Ico_mem_nhdsGE hT] with t ht
    rcases ht.1.eq_or_lt with rfl | hp
    · simp only [ke, fe, zero_smul, add_zero]
      exact ⟨hg₀, eq₀⟩
    simp only [kn t hp.ne', fn t hp.ne']
    obtain ⟨h₁, h₂⟩ := sol.2.2.1 t ⟨hp, ht.2⟩
    exact transport_kahler j hj hq t A χ (φ t) h₁ h₂
  · obtain ⟨ε, hε, hbound⟩ := init
    intro K _
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro r hr
    filter_upwards [hbound, hε.eventually (gt_mem_nhds hr),
      self_mem_nhdsWithin] with t ht he hp
    intro x _
    rw [fn t (ne_of_gt hp), fe, Real.dist_eq, abs_sub_comm]
    exact (ht x).trans_lt he
  intro K hc
  obtain ⟨L, hL, h⟩ := cap K hc
  refine ⟨L, hL, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with t ht hp
  intro x hx v
  rw [kn t (ne_of_gt hp), hq t]
  exact ht x hx v

/-- Upper comparison on the common labels for the original restart. -/
theorem restart_upper (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (G V : Type)
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] : RestartUpper E G V := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro j hj T hT A χ μ φ g sol g₀ h U hu herm eq init cap
  obtain ⟨k, _, hk, _, tr, scalar⟩ :=
    restart_trace j hj hT sol g₀ h U hu herm eq init cap
  intro x y ε hε
  filter_upwards [open_intrinsic_upper scalar x y ε hε, self_mem_nhdsWithin] with t ht hp
  rw [hk] at ht
  exact (forward_distance_le j hj (k t) (g t) (tr t (ne_of_gt hp)).1 x y).trans ht

end MMPCheck.Projective
end
