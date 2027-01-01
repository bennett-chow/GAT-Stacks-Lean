/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CurvDerivGeodesicJetChildren
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Existence
import DifferentialGeometry.Geometry.Connection.ParallelTransport.AffineReparam

/-! # Child J2: a parallel field along a smooth curve on all of `ℝ`

Proof of `CurvDerivGeodesicJetParallelStatement`.

* Forward in time: `exists_global_parallel_transport_on_Ioo` gives a parallel field on
  `(-δ, L + δ)`.
* Backward in time: the same lemma for the reversed curve `s ↦ γ (-s)`, pulled back by
  `covDeriv_comp_affine` with `c = -1`, `d = 0`.
* The two are glued at `0` by `parallel_transport_unique_of_eq_at_point`, giving a parallel
  field on `(-L, L)` with value `v` at `0`, for every `L > 0`.
* These fields agree on overlaps (uniqueness again); `V t := S_{⌈|t|⌉₊} t` is parallel on
  all of `ℝ`, since near `t` it coincides with `S_{⌈|t|⌉₊ + 1}`.
* `parallel_transport_preserves_inner_product` on `[min 0 t, max 0 t]` gives the constant
  length.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Glue

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- `chartRepAt` only sees the curve and the field values, as elements of `E`. -/
theorem parallelJet_chartRepAt_congr {γ₁ γ₂ : ℝ → M} (h : γ₁ = γ₂)
    {V₁ : ∀ t, TangentSpace 𝓘(ℝ, E) (γ₁ t)} {V₂ : ∀ t, TangentSpace 𝓘(ℝ, E) (γ₂ t)}
    (hV : ∀ s, (V₁ s : E) = (V₂ s : E)) (t : ℝ) :
    chartRepAt γ₁ V₁ t = chartRepAt γ₂ V₂ t := by
  subst h
  have hV' : V₁ = V₂ := funext hV
  subst hV'
  rfl

/-- `covDerivAlong` only sees the curve and the field values, as elements of `E`. -/
theorem parallelJet_covDerivAlong_congr (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ₁ γ₂ : ℝ → M} (h : γ₁ = γ₂)
    {V₁ : ∀ t, TangentSpace 𝓘(ℝ, E) (γ₁ t)} {V₂ : ∀ t, TangentSpace 𝓘(ℝ, E) (γ₂ t)}
    (hV : ∀ s, (V₁ s : E) = (V₂ s : E)) (t : ℝ) :
    (covDerivAlong g γ₁ V₁ t : E) = (covDerivAlong g γ₂ V₂ t : E) := by
  subst h
  have hV' : V₁ = V₂ := funext hV
  subst hV'
  rfl

/-- A field agreeing near `t` with a field parallel at `t` is parallel at `t`. -/
theorem parallelJet_of_eventuallyEq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : ℝ → M)
    {V W : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)} {t : ℝ} (h : ∀ᶠ s in 𝓝 t, V s = W s)
    (hd : DifferentiableAt ℝ (chartRepAt γ W t) t) (hp : covDerivAlong g γ W t = 0) :
    DifferentiableAt ℝ (chartRepAt γ V t) t ∧ covDerivAlong g γ V t = 0 := by
  refine ⟨?_, ?_⟩
  · rw [(Variation.chartRepAt_eventuallyEq_of_eventuallyEq (I := 𝓘(ℝ, E)) γ h)
      |>.differentiableAt_iff]
    exact hd
  · rw [Variation.covDerivAlong_congr_of_eventuallyEq (I := 𝓘(ℝ, E)) g γ h]
    exact hp

/-- **Backward parallel transport.** For `L > 0` there is a field with value `v` at `0`,
parallel on `(-(L + δ), δ)`, from the forward lemma for the reversed curve. -/
theorem parallelJet_exists_backward (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ) {L : ℝ} (hL : 0 < L)
    (v : TangentSpace 𝓘(ℝ, E) (γ 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t), V 0 = v ∧
      (∀ t ∈ Ioo (-(L + δ)) δ, DifferentiableAt ℝ (chartRepAt γ V t) t) ∧
      (∀ t ∈ Ioo (-(L + δ)) δ, covDerivAlong g γ V t = 0) := by
  let γr : ℝ → M := fun s => γ (-s)
  have hγr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (((2 : ℕ) : ℕ∞)) γr :=
    (hγ.comp (contDiff_neg.contMDiff (n := ∞))).of_le (by exact_mod_cast le_top)
  obtain ⟨δ, hδ, B, hB0, hBd, hBp⟩ :=
    Variation.exists_global_parallel_transport_on_Ioo (I := 𝓘(ℝ, E)) g γr (N := 2) le_rfl
      hγr hL (show TangentSpace 𝓘(ℝ, E) (γr 0) from (v : E))
  let V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t) := fun t => (B (-t) : E)
  have hcurve : γ = fun s => γr (-1 * s + 0) := by
    funext s
    simp [γr]
  have hfield : ∀ s, (V s : E) = (B (-1 * s + 0) : E) := by
    intro s
    exact congrArg (fun r => (B r : E)) (by ring)
  have hmem : ∀ t ∈ Ioo (-(L + δ)) δ, -1 * t + 0 ∈ Ioo (-δ) (L + δ) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨δ, hδ, V, ?_, ?_, ?_⟩
  · exact (congrArg (fun r => (B r : E)) (neg_zero : (-0 : ℝ) = 0)).trans hB0
  · intro t ht
    rw [parallelJet_chartRepAt_congr hcurve hfield t]
    change DifferentiableAt ℝ (fun s => chartRepAt γr B (-1 * t + 0) (-1 * s + 0)) t
    have hA : DifferentiableAt ℝ (fun s : ℝ => -1 * s + 0) t := by fun_prop
    exact DifferentiableAt.comp (g := chartRepAt γr B (-1 * t + 0))
      (f := fun s : ℝ => -1 * s + 0) t (hBd _ (hmem t ht)) hA
  · intro t ht
    have h1 := parallelJet_covDerivAlong_congr g hcurve hfield t
    have h2 := covDeriv_comp_affine (I := 𝓘(ℝ, E)) g γr B (-1) 0 t
    rw [hBp _ (hmem t ht), smul_zero] at h2
    exact h1.trans h2

/-- **Two-sided parallel transport on `(-L, L)`**, glued at `0` by uniqueness. -/
theorem parallelJet_exists_twoSided (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ) {L : ℝ} (hL : 0 < L)
    (v : TangentSpace 𝓘(ℝ, E) (γ 0)) :
    ∃ V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t), V 0 = v ∧
      (∀ t ∈ Ioo (-L) L, DifferentiableAt ℝ (chartRepAt γ V t) t) ∧
      (∀ t ∈ Ioo (-L) L, covDerivAlong g γ V t = 0) := by
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (((2 : ℕ) : ℕ∞)) γ :=
    hγ.of_le (by exact_mod_cast le_top)
  obtain ⟨δF, hδF, F, hF0, hFd, hFp⟩ :=
    Variation.exists_global_parallel_transport_on_Ioo (I := 𝓘(ℝ, E)) g γ (N := 2) le_rfl
      hγ2 hL v
  obtain ⟨δB, hδB, B, hB0, hBd, hBp⟩ := parallelJet_exists_backward g γ hγ hL v
  set ε : ℝ := min δF δB / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hεF : ε < δF := by have := min_le_left δF δB; linarith
  have hεB : ε < δB := by have := min_le_right δF δB; linarith
  have hsubF : Icc (-ε) ε ⊆ Ioo (-δF) (L + δF) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsubB : Icc (-ε) ε ⊆ Ioo (-(L + δB)) δB := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hagree : ∀ s ∈ Icc (-ε) ε, F s = B s :=
    Variation.parallel_transport_unique_of_eq_at_point (I := 𝓘(ℝ, E)) g γ le_rfl hγ2 F B
      (fun s hs => hFd s (hsubF hs)) (fun s hs => hBd s (hsubB hs))
      (fun s hs => hFp s (hsubF hs)) (fun s hs => hBp s (hsubB hs))
      ⟨by linarith, by linarith⟩ (hF0.trans hB0.symm)
  let V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t) := fun s => if 0 ≤ s then F s else B s
  have hloc : ∀ t ∈ Ioo (-L) L,
      DifferentiableAt ℝ (chartRepAt γ V t) t ∧ covDerivAlong g γ V t = 0 := by
    intro t ht
    by_cases htε : -ε < t
    · have heq : ∀ᶠ s in 𝓝 t, V s = F s := by
        filter_upwards [eventually_gt_nhds htε] with s hs
        by_cases h0 : 0 ≤ s
        · simp [V, h0]
        · simp only [V, h0, ↓reduceIte]
          exact (hagree s ⟨hs.le, by linarith [not_le.mp h0]⟩).symm
      exact parallelJet_of_eventuallyEq g γ heq
        (hFd t ⟨by linarith, by linarith [ht.2]⟩) (hFp t ⟨by linarith, by linarith [ht.2]⟩)
    · have htneg : t < 0 := by linarith [not_lt.mp htε]
      have heq : ∀ᶠ s in 𝓝 t, V s = B s := by
        filter_upwards [eventually_lt_nhds htneg] with s hs
        simp [V, not_le.mpr hs]
      exact parallelJet_of_eventuallyEq g γ heq
        (hBd t ⟨by linarith [ht.1], by linarith⟩) (hBp t ⟨by linarith [ht.1], by linarith⟩)
  refine ⟨V, ?_, fun t ht => (hloc t ht).1, fun t ht => (hloc t ht).2⟩
  simp [V, hF0]

end Glue

/-- **Child J2** (`CurvDerivGeodesicJetParallelStatement`): Levi-Civita parallel transport
along a smooth curve exists on all of `ℝ` and preserves `g`-length. -/
theorem curvDerivGeodesicJetParallel : CurvDerivGeodesicJetParallelStatement.{u} E := by
  intro M _ _ _ _ _ _ g γ hγ v
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (((2 : ℕ) : ℕ∞)) γ :=
    hγ.of_le (by exact_mod_cast le_top)
  have hS : ∀ n : ℕ, ∃ V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t), V 0 = v ∧
      (∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), DifferentiableAt ℝ (chartRepAt γ V t) t) ∧
      (∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), covDerivAlong g γ V t = 0) :=
    fun n => parallelJet_exists_twoSided g γ hγ (by positivity) v
  choose S hS0 hSd hSp using hS
  have hsub : ∀ (n : ℕ) (a : ℝ), a ≤ n → Icc (-a) a ⊆ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
    fun n a ha s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hagree : ∀ m n : ℕ, ∀ s : ℝ, |s| ≤ m → |s| ≤ n → S m s = S n s := by
    intro m n s hm hn
    have ha : (0 : ℝ) ≤ |s| := abs_nonneg s
    exact Variation.parallel_transport_unique_of_eq_at_point (I := 𝓘(ℝ, E)) g γ le_rfl hγ2
      (S m) (S n) (lo := -|s|) (hi := |s|)
      (fun r hr => hSd m r (hsub m _ hm hr)) (fun r hr => hSd n r (hsub n _ hn hr))
      (fun r hr => hSp m r (hsub m _ hm hr)) (fun r hr => hSp n r (hsub n _ hn hr))
      (t₀ := 0) ⟨by linarith, ha⟩ ((hS0 m).trans (hS0 n).symm) s
      ⟨neg_abs_le s, le_abs_self s⟩
  let V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t) := fun t => S ⌈|t|⌉₊ t
  have hloc : ∀ t, DifferentiableAt ℝ (chartRepAt γ V t) t ∧ covDerivAlong g γ V t = 0 := by
    intro t
    set m : ℕ := ⌈|t|⌉₊ + 1 with hm
    have htm : |t| + 1 ≤ m := by
      rw [hm]; push_cast; linarith [Nat.le_ceil |t|]
    have heq : ∀ᶠ s in 𝓝 t, V s = S m s := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const
        (lt_add_one |t|)] with s hs
      have hs' : |s| ≤ (m : ℝ) := by linarith
      exact hagree _ m s (Nat.le_ceil _) hs'
    have htmem : t ∈ Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
      have := neg_abs_le t
      have := le_abs_self t
      exact ⟨by linarith, by linarith⟩
    exact parallelJet_of_eventuallyEq g γ heq (hSd m t htmem) (hSp m t htmem)
  have hV0 : V 0 = v := hS0 _
  refine ⟨V, hV0, fun t => (hloc t).1, fun t => (hloc t).2, ?_⟩
  intro t
  have hconst := Variation.parallel_transport_preserves_inner_product (I := 𝓘(ℝ, E)) g γ
    le_rfl hγ2 (lo := min 0 t) (hi := max 0 t) V V (fun s _ => (hloc s).1)
    (fun s _ => (hloc s).1) (fun s _ => (hloc s).2) (fun s _ => (hloc s).2)
  rw [hconst t ⟨min_le_right _ _, le_max_right _ _⟩,
    ← hconst 0 ⟨min_le_left _ _, le_max_left _ _⟩, hV0]

end RicciFlow.Bamler.Structure
