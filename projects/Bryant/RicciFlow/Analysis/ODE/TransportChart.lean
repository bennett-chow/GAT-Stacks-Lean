/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.VariationalInvertibility
import RicciFlow.Geometry.Manifold.ParametricSmoothInverse

/-!
# Actual local transport charts of parameter-dependent ODE solutions

Identity initial data makes the derivative of the map `(t,w) ↦ (t,γ(w,t))`
at time zero an invertible shear. The actual variational equation preserves
spatial invertibility throughout the controlled time interval. The common
inverse theorem therefore produces
actual inverse charts with all spatial jets jointly continuous in a merely
topological parameter. These charts are local near any controlled time slice;
no global injectivity of the solution family is asserted.
-/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff

namespace ParametricODE

/-- The actual differential of a time-preserving trajectory map is the
canonical block shear when its spatial derivative is a continuous linear
equivalence. This formula is valid at any time and needs only the displayed
actual first derivatives. -/
theorem hasFDerivAt_transportMap_of_equiv {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ : X → ℝ → X} {t : ℝ} {x v : X} (B : X ≃L[ℝ] X)
    (hd : DifferentiableAt ℝ (fun q : ℝ × X => γ q.2 q.1) (t, x))
    (hi : HasFDerivAt (fun y => γ y t) B.toContinuousLinearMap x)
    (ht : HasDerivAt (γ x) v t) :
    HasFDerivAt (fun q : ℝ × X => (q.1, γ q.2 q.1))
      ((ContinuousLinearEquiv.refl ℝ ℝ).skewProd B
        (ContinuousLinearMap.toSpanSingleton ℝ v)).toContinuousLinearMap (t, x) := by
  let L := fderiv ℝ (fun q : ℝ × X => γ q.2 q.1) (t, x)
  have hs : L.comp (ContinuousLinearMap.inr ℝ ℝ X) = B.toContinuousLinearMap := by
    have h := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    exact h.unique hi
  have htime : L.comp (ContinuousLinearMap.inl ℝ ℝ X) =
      ContinuousLinearMap.toSpanSingleton ℝ v := by
    have h : HasFDerivAt (γ x) (L.comp (ContinuousLinearMap.inl ℝ ℝ X)) t := by
      simpa only [Function.comp_def] using
        hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
    exact h.unique ht.hasFDerivAt
  have hprod : HasFDerivAt (fun q : ℝ × X => (q.1, γ q.2 q.1))
      ((ContinuousLinearMap.fst ℝ ℝ X).prod L) (t, x) :=
    hasFDerivAt_fst.prodMk hd.hasFDerivAt
  apply hprod.congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  change (z.1, L z) = (z.1, B z.2 + z.1 • v)
  have hz : L z = B z.2 + z.1 • v := by
    have hsplit : z = (0, z.2) + (z.1, 0) := by simp
    rw [hsplit, map_add]
    have h1 := congrArg (fun M : X →L[ℝ] X => M z.2) hs
    have h2 := congrArg (fun M : ℝ →L[ℝ] X => M z.1) htime
    simpa using congrArg₂ (fun a b : X => a + b) h1 h2
  exact Prod.ext rfl hz

/-- The derivative of an actual trajectory chart with identity initial data is
the canonical invertible shear. Joint differentiability, the initial identity
on a neighborhood, and the actual time derivative suffice. -/
theorem hasFDerivAt_transportMap_initial {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ : X → ℝ → X} {x v : X}
    (hd : DifferentiableAt ℝ (fun q : ℝ × X => γ q.2 q.1) (0, x))
    (hi : (fun y => γ y 0) =ᶠ[𝓝 x] id)
    (ht : HasDerivAt (γ x) v 0) :
    HasFDerivAt (fun q : ℝ × X => (q.1, γ q.2 q.1))
      ((ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ X)
        (ContinuousLinearMap.toSpanSingleton ℝ v)).toContinuousLinearMap (0, x) := by
  exact hasFDerivAt_transportMap_of_equiv (ContinuousLinearEquiv.refl ℝ X) hd
    ((hasFDerivAt_id x).congr_of_eventuallyEq hi) ht

universe u v

/-- Identity initial data and a smooth actual ODE produce one common local
physical transport chart at any controlled time and its actual inverse.
The same neighborhoods work for every derivative order and all parameters in the returned open set.
The inverse laws are asserted only on the controlled source and target. -/
theorem exists_common_transport_chart_at {P : Type v} {X : Type u}
    [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X]
    {A : Set X} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIconv : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {γ : P → X → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V)
    (p₀ : P) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : X} (hx₀ : x₀ ∈ A) :
    ∃ r > 0, closedBall (t₀, x₀) (2 * r) ⊆ I ×ˢ A ∧
      ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
        ∃ W : TopologicalSpace.Opens (ℝ × X), (t₀, γ p₀ x₀ t₀) ∈ W ∧
          ∃ G : P → (ℝ × X) → (ℝ × X),
            (∀ p ∈ U, ContDiffOn ℝ ∞ (G p) W) ∧
            (∀ j, Continuous (fun q : U × W => iteratedFDeriv ℝ j (G q.1) q.2)) ∧
            (∀ p ∈ U, ∀ y ∈ W, G p y ∈ ball (t₀, x₀) (r / 2) ∧
              (G p y).1 = y.1 ∧ γ p (G p y).2 (G p y).1 = y.2) ∧
            (∀ p ∈ U, ∀ z ∈ ball (t₀, x₀) r,
              (z.1, γ p z.2 z.1) ∈ W → G p (z.1, γ p z.2 z.1) = z) := by
  let Φ : P → (ℝ × X) → (ℝ × X) := fun p q => (q.1, γ p q.2 q.1)
  have hid : ∀ p : P, ContDiffOn ℝ ∞ (fun x : X => x) A := fun _ => contDiffOn_id
  have hidj (j : ℕ) : ContinuousOn (fun q : P × X =>
      iteratedFDeriv ℝ j (fun x : X => x) q.2) (univ ×ˢ A) :=
    continuousOn_iteratedFDeriv_const hA contDiffOn_id j
  have hgs := contDiffOn_solution hA hI hIconv hzero hJ hV hIJ hvs hid hinit hγ hstay
  have hgj := continuousOn_iteratedFDeriv_solution hA hI hIconv hzero hJ hV hIJ
    hvs hvj hid hidj hinit hγ hstay
  have hΦs (p : P) : ContDiffOn ℝ ∞ (Φ p) (I ×ˢ A) :=
    contDiffOn_fst.prodMk (hgs p)
  have hΦj (j : ℕ) : ContinuousOn (fun q : P × (ℝ × X) =>
      iteratedFDeriv ℝ j (Φ q.1) q.2) (univ ×ˢ (I ×ˢ A)) :=
    continuousOn_iteratedFDeriv_prodMk (hI.prod hA) (fun _ => contDiffOn_fst) hgs
      (continuousOn_iteratedFDeriv_const (hI.prod hA) contDiffOn_fst) hgj j
  obtain ⟨C, hC⟩ := isInvertible_fderiv_solution hA hI hIconv hzero hJ hV hIJ
    (hvs p₀) (hinit p₀) (hγ p₀) (hstay p₀) hx₀ ht₀
  let B := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd C
    (ContinuousLinearMap.toSpanSingleton ℝ (v p₀ t₀ (γ p₀ x₀ t₀)))
  have hB : fderiv ℝ (Φ p₀) (t₀, x₀) = B.toContinuousLinearMap := by
    apply HasFDerivAt.fderiv
    apply hasFDerivAt_transportMap_of_equiv
    · exact ((hgs p₀).contDiffAt ((hI.prod hA).mem_nhds ⟨ht₀, hx₀⟩)).differentiableAt
        (by simp)
    · have hs := (hgs p₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hx => ⟨ht₀, hx⟩)
      rw [hC]
      exact ((hs.contDiffAt (hA.mem_nhds hx₀)).differentiableAt (by simp)).hasFDerivAt
    · exact hγ p₀ x₀ hx₀ t₀ ht₀
  obtain ⟨r, hr, U, hp₀, hball, W, _, hbase, _, _, G, _, hGs, hGj,
    hright, hleft, _⟩ := ParametricInverse.exists_common_smooth_inverse Φ
      (hI.prod hA) ⟨ht₀, hx₀⟩ p₀ hΦs hΦj B hB
  refine ⟨r, hr, hball, U, hp₀, W, hbase, G, hGs, hGj, ?_, hleft⟩
  intro p hp y hy
  have h := hright p hp y hy
  refine ⟨h.1, ?_, ?_⟩
  · simpa only [Φ] using congrArg (fun z : ℝ × X => z.1) h.2.1
  · exact congrArg (fun z : ℝ × X => z.2) h.2.1

/-- Identity initial data and a smooth actual ODE produce one common local
physical transport chart and its actual inverse. The same neighborhoods work
for every derivative order and all parameters in the returned open set.
The inverse laws are asserted only on the controlled source and target. -/
theorem exists_common_transport_chart {P : Type v} {X : Type u}
    [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X]
    {A : Set X} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIconv : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {γ : P → X → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V)
    (p₀ : P) {x₀ : X} (hx₀ : x₀ ∈ A) :
    ∃ r > 0, closedBall (0, x₀) (2 * r) ⊆ I ×ˢ A ∧
      ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
        ∃ W : TopologicalSpace.Opens (ℝ × X), (0, x₀) ∈ W ∧
          ∃ G : P → (ℝ × X) → (ℝ × X),
            (∀ p ∈ U, ContDiffOn ℝ ∞ (G p) W) ∧
            (∀ j, Continuous (fun q : U × W => iteratedFDeriv ℝ j (G q.1) q.2)) ∧
            (∀ p ∈ U, ∀ y ∈ W, G p y ∈ ball (0, x₀) (r / 2) ∧
              (G p y).1 = y.1 ∧ γ p (G p y).2 (G p y).1 = y.2) ∧
            (∀ p ∈ U, ∀ z ∈ ball (0, x₀) r,
              (z.1, γ p z.2 z.1) ∈ W → G p (z.1, γ p z.2 z.1) = z) := by
  simpa only [hinit p₀ x₀ hx₀] using
    exists_common_transport_chart_at hA hI hIconv hzero hJ hV hIJ
      hvs hvj hinit hγ hstay p₀ hzero hx₀

end ParametricODE
