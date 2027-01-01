/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.TransportChart
import RicciFlow.Analysis.ODE.IntegralAlongSolution

/-!
# Actual finite-history primitives in physical transport coordinates

A smooth inverse trajectory chart transports the actual anchored integral to
physical coordinates. Its differential applied to `(1,v)` is the forcing.
The arbitrary external parameter has no differentiable structure.
-/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff

namespace ParametricODE

private theorem fderiv_eq_of_primitive_along_curve {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {I : Set ℝ} (hI : IsOpen I) (hIc : OrdConnected I) {a t : ℝ}
    (ha : a ∈ I) (ht : t ∈ I) {γ : ℝ → X} {v : X}
    (hγ : HasDerivAt γ v t) {f : ℝ × X → F}
    (hf : ContinuousOn (fun s => f (s, γ s)) I)
    {j : ℝ × X → F} (hj : DifferentiableAt ℝ j (t, γ t))
    (he : (fun s => j (s, γ s)) =ᶠ[𝓝 t]
      (fun s => ∫ u in a..s, f (u, γ u))) :
    fderiv ℝ j (t, γ t) (1, v) = f (t, γ t) := by
  have hpath : HasDerivAt (fun s => j (s, γ s))
      (fderiv ℝ j (t, γ t) (1, v)) t :=
    hj.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hγ)
  exact hpath.unique ((intervalIntegral.hasDerivAt_primitive_of_continuousOn
    hI hIc ha ht hf).congr_of_eventuallyEq he)

universe u v w

/-- An actual smooth ODE with identity initial data and a smooth forcing produce
a finite-history primitive near any controlled time slice. All spatial
jets are jointly continuous in the arbitrary topological parameter, and the
actual differential satisfies the transport equation on that neighborhood.
The integration anchor `τ` is independent of the chart labeling time zero;
the whole trajectory interval is controlled, while the inverse chart is local. -/
theorem exists_common_transport_primitive_at {P : Type v} {X : Type u} {F : Type w}
    [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Set X} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIconv : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (τ : ℝ) (hτ : τ ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {γ : P → X → ℝ → X}
    (hinit : ∀ p x, x ∈ A → γ p x 0 = x)
    (hγ : ∀ p x, x ∈ A → ∀ t ∈ I, HasDerivAt (γ p x) (v p t (γ p x t)) t)
    (hstay : ∀ p x, x ∈ A → ∀ t ∈ I, γ p x t ∈ V)
    {f : P → (ℝ × X) → F}
    (hfs : ∀ p, ContDiffOn ℝ ∞ (f p) (J ×ˢ V))
    (hfj : ∀ j, ContinuousOn (fun q : P × (ℝ × X) =>
      iteratedFDeriv ℝ j (f q.1) q.2) (univ ×ˢ (J ×ˢ V)))
    (p₀ : P) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : X} (hx₀ : x₀ ∈ A) :
    ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ∃ W : TopologicalSpace.Opens (ℝ × X), (t₀, γ p₀ x₀ t₀) ∈ W ∧
        (W : Set (ℝ × X)) ⊆ I ×ˢ V ∧
        ∃ G : P → (ℝ × X) → (ℝ × X),
          (∀ p ∈ U, ∀ y ∈ W, G p y ∈ I ×ˢ A ∧
            (G p y).1 = y.1 ∧ γ p (G p y).2 (G p y).1 = y.2) ∧
          let H : P → (ℝ × X) → F := fun p y =>
            ∫ s in τ..(G p y).1, f p (s, γ p (G p y).2 s)
          (∀ p ∈ U, ContDiffOn ℝ ∞ (H p) W) ∧
          (∀ j, Continuous (fun q : U × W => iteratedFDeriv ℝ j (H q.1) q.2)) ∧
          (∀ p ∈ U, ∀ y ∈ W, fderiv ℝ (H p) y (1, v p y.1 y.2) = f p y) := by
  obtain ⟨r, hr, hball, U, hp₀, W, hW₀, G, hGs, hGj, hright, hleft⟩ :=
    exists_common_transport_chart_at hA hI hIconv hzero hJ hV hIJ
      hvs hvj hinit hγ hstay p₀ ht₀ hx₀
  have hmap (p : P) (hp : p ∈ U) {y : ℝ × X} (hy : y ∈ W) : G p y ∈ I ×ˢ A := by
    apply hball
    exact closedBall_subset_closedBall (by linarith : r / 2 ≤ 2 * r)
      (ball_subset_closedBall (hright p hp y hy).1)
  have hWV : (W : Set (ℝ × X)) ⊆ I ×ˢ V := by
    intro y hy
    have hm := hmap p₀ hp₀ hy
    have he := hright p₀ hp₀ y hy
    exact ⟨he.2.1 ▸ hm.1, he.2.2 ▸ hstay p₀ _ hm.2 _ hm.1⟩
  let B : P → (ℝ × X) → F := fun p q => ∫ s in τ..q.1, f p (s, γ p q.2 s)
  have hid : ∀ p : P, ContDiffOn ℝ ∞ (fun x : X => x) A := fun _ => contDiffOn_id
  have hidj (j : ℕ) : ContinuousOn (fun q : P × X =>
      iteratedFDeriv ℝ j (fun x : X => x) q.2) (univ ×ˢ A) :=
    continuousOn_iteratedFDeriv_const hA contDiffOn_id j
  have hBs (p : P) : ContDiffOn ℝ ∞ (B p) (I ×ˢ A) :=
    contDiffOn_integral_along_solution_from hA hI hIconv hzero τ hτ hJ hV hIJ
      hvs hid hinit hγ hstay hfs p
  have hBj (j : ℕ) : ContinuousOn (fun q : P × (ℝ × X) =>
      iteratedFDeriv ℝ j (B q.1) q.2) (univ ×ˢ (I ×ˢ A)) :=
    continuousOn_iteratedFDeriv_integral_along_solution_from
      hA hI hIconv hzero τ hτ hJ hV hIJ
      hvs hvj hid hidj hinit hγ hstay hfs hfj j
  let H : P → (ℝ × X) → F := fun p y => B p (G p y)
  have hHs (p : P) (hp : p ∈ U) : ContDiffOn ℝ ∞ (H p) W :=
    (hBs p).comp (hGs p hp) (fun _ hy => hmap p hp hy)
  have hHj (j : ℕ) : Continuous (fun q : U × W => iteratedFDeriv ℝ j (H q.1) q.2) := by
    have hg (k : ℕ) : Continuous (fun q : U × W =>
        iteratedFDerivWithin ℝ k (G q.1) W q.2) := by
      apply (hGj k).congr
      intro q
      exact (iteratedFDerivWithin_of_isOpen k W.isOpen q.2.property).symm
    have hb (k : ℕ) : Continuous (fun q : U × (I ×ˢ A) =>
        iteratedFDerivWithin ℝ k (B q.1) (I ×ˢ A) q.2) := by
      apply ((hBj k).comp_continuous
        (continuous_subtype_val.prodMap continuous_subtype_val)
        (fun q => ⟨mem_univ _, q.2.property⟩)).congr
      intro q
      exact (iteratedFDerivWithin_of_isOpen k (hI.prod hA) q.2.property).symm
    have hj := continuous_iteratedFDerivWithin_comp_joint W.isOpen (hI.prod hA)
      (fun p : U => hGs p p.property) (fun p : U => hBs p)
      (fun p : U => fun _ hy => hmap p p.property hy) hg hb j
    apply hj.congr
    intro q
    exact iteratedFDerivWithin_of_isOpen j W.isOpen q.2.property
  refine ⟨U, hp₀, W, hW₀, hWV, G, ?_, hHs, hHj, ?_⟩
  · intro p hp y hy
    exact ⟨hmap p hp hy, (hright p hp y hy).2⟩
  · intro p hp y hy
    let z := G p y
    have hz : z ∈ I ×ˢ A := hmap p hp hy
    have he := hright p hp y hy
    have hpoint : (z.1, γ p z.2 z.1) = y := Prod.ext he.2.1 he.2.2
    have hcurve : ContinuousOn (γ p z.2) I := fun s hs =>
      (hγ p z.2 hz.2 s hs).continuousAt.continuousWithinAt
    have hfc : ContinuousOn (fun s => f p (s, γ p z.2 s)) I :=
      (hfs p).continuousOn.comp (continuousOn_id.prodMk hcurve)
        (fun s hs => ⟨hIJ hs, hstay p z.2 hz.2 s hs⟩)
    have hballr : z ∈ ball (t₀, x₀) r :=
      ball_subset_ball (by linarith : r / 2 ≤ r) he.1
    have hpath : ContinuousAt (fun s => (s, γ p z.2 s)) z.1 :=
      continuousAt_id.prodMk (hγ p z.2 hz.2 z.1 hz.1).continuousAt
    have hpathW : ∀ᶠ s in 𝓝 z.1, (s, γ p z.2 s) ∈ W :=
      hpath.preimage_mem_nhds (W.isOpen.mem_nhds (hpoint.symm ▸ hy))
    have hline : ∀ᶠ s in 𝓝 z.1, (s, z.2) ∈ ball (t₀, x₀) r :=
      (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
        (isOpen_ball.mem_nhds hballr)
    have hident : (fun s => H p (s, γ p z.2 s)) =ᶠ[𝓝 z.1]
        (fun s => ∫ u in τ..s, f p (u, γ p z.2 u)) := by
      filter_upwards [hpathW, hline] with s hsW hsB
      change B p (G p (s, γ p z.2 s)) = _
      rw [hleft p hp (s, z.2) hsB hsW]
    have hd : DifferentiableAt ℝ (H p) (z.1, γ p z.2 z.1) := by
      rw [hpoint]
      exact ((hHs p hp).contDiffAt (W.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have ht := fderiv_eq_of_primitive_along_curve hI hIconv.ordConnected hτ hz.1
      (hγ p z.2 hz.2 z.1 hz.1) hfc hd hident
    have htime : z.1 = y.1 := he.2.1
    have hspace : γ p z.2 z.1 = y.2 := he.2.2
    rw [hpoint, hspace, htime] at ht
    exact ht

/-- An actual smooth ODE with identity initial data and a smooth forcing produce
a finite-history primitive on one common physical neighborhood. All spatial
jets are jointly continuous in the arbitrary topological parameter, and the
actual differential satisfies the transport equation on that neighborhood.
The integration anchor `τ` is independent of the chart labeling time zero;
the whole trajectory interval is controlled, while the inverse chart is local. -/
theorem exists_common_transport_primitive_from {P : Type v} {X : Type u} {F : Type w}
    [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Set X} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIconv : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (τ : ℝ) (hτ : τ ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {γ : P → X → ℝ → X}
    (hinit : ∀ p x, x ∈ A → γ p x 0 = x)
    (hγ : ∀ p x, x ∈ A → ∀ t ∈ I, HasDerivAt (γ p x) (v p t (γ p x t)) t)
    (hstay : ∀ p x, x ∈ A → ∀ t ∈ I, γ p x t ∈ V)
    {f : P → (ℝ × X) → F}
    (hfs : ∀ p, ContDiffOn ℝ ∞ (f p) (J ×ˢ V))
    (hfj : ∀ j, ContinuousOn (fun q : P × (ℝ × X) =>
      iteratedFDeriv ℝ j (f q.1) q.2) (univ ×ˢ (J ×ˢ V)))
    (p₀ : P) {x₀ : X} (hx₀ : x₀ ∈ A) :
    ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ∃ W : TopologicalSpace.Opens (ℝ × X), (0, x₀) ∈ W ∧ (W : Set (ℝ × X)) ⊆ I ×ˢ V ∧
        ∃ G : P → (ℝ × X) → (ℝ × X),
          (∀ p ∈ U, ∀ y ∈ W, G p y ∈ I ×ˢ A ∧
            (G p y).1 = y.1 ∧ γ p (G p y).2 (G p y).1 = y.2) ∧
          let H : P → (ℝ × X) → F := fun p y =>
            ∫ s in τ..(G p y).1, f p (s, γ p (G p y).2 s)
          (∀ p ∈ U, ContDiffOn ℝ ∞ (H p) W) ∧
          (∀ j, Continuous (fun q : U × W => iteratedFDeriv ℝ j (H q.1) q.2)) ∧
          (∀ p ∈ U, ∀ y ∈ W, fderiv ℝ (H p) y (1, v p y.1 y.2) = f p y) ∧
          (∀ p ∈ U, ∀ x, (0, x) ∈ W →
            H p (0, x) = ∫ s in τ..0, f p (s, γ p x s)) := by
  obtain ⟨U, hp₀, W, hW₀, hWV, G, hG, hHs, hHj, htransport⟩ :=
    exists_common_transport_primitive_at hA hI hIconv hzero τ hτ hJ hV hIJ
      hvs hvj hinit hγ hstay hfs hfj p₀ hzero hx₀
  refine ⟨U, hp₀, W, ?_, hWV, G, hG, hHs, hHj, htransport, ?_⟩
  · simpa only [hinit p₀ x₀ hx₀] using hW₀
  · intro p hp x hx
    have hg := hG p hp (0, x) hx
    have hg₁ : (G p (0, x)).1 = 0 := hg.2.1
    have hg₂ : (G p (0, x)).2 = x := by
      have he := hg.2.2
      rw [hg₁, hinit p _ hg.1.2] at he
      exact he
    change (∫ s in τ..(G p (0, x)).1, f p (s, γ p (G p (0, x)).2 s)) = _
    rw [hg₁, hg₂]

/-- An actual smooth ODE with identity initial data and a smooth forcing produce
a finite-history primitive on one common physical neighborhood. All spatial
jets are jointly continuous in the arbitrary topological parameter, and the
actual differential satisfies the transport equation on that neighborhood. -/
theorem exists_common_transport_primitive {P : Type v} {X : Type u} {F : Type w}
    [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Set X} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIconv : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {γ : P → X → ℝ → X}
    (hinit : ∀ p x, x ∈ A → γ p x 0 = x)
    (hγ : ∀ p x, x ∈ A → ∀ t ∈ I, HasDerivAt (γ p x) (v p t (γ p x t)) t)
    (hstay : ∀ p x, x ∈ A → ∀ t ∈ I, γ p x t ∈ V)
    {f : P → (ℝ × X) → F}
    (hfs : ∀ p, ContDiffOn ℝ ∞ (f p) (J ×ˢ V))
    (hfj : ∀ j, ContinuousOn (fun q : P × (ℝ × X) =>
      iteratedFDeriv ℝ j (f q.1) q.2) (univ ×ˢ (J ×ˢ V)))
    (p₀ : P) {x₀ : X} (hx₀ : x₀ ∈ A) :
    ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ∃ W : TopologicalSpace.Opens (ℝ × X), (0, x₀) ∈ W ∧ (W : Set (ℝ × X)) ⊆ I ×ˢ V ∧
        ∃ G : P → (ℝ × X) → (ℝ × X),
          (∀ p ∈ U, ∀ y ∈ W, G p y ∈ I ×ˢ A ∧
            (G p y).1 = y.1 ∧ γ p (G p y).2 (G p y).1 = y.2) ∧
          let H : P → (ℝ × X) → F := fun p y =>
            ∫ s in (0 : ℝ)..(G p y).1, f p (s, γ p (G p y).2 s)
          (∀ p ∈ U, ContDiffOn ℝ ∞ (H p) W) ∧
          (∀ j, Continuous (fun q : U × W => iteratedFDeriv ℝ j (H q.1) q.2)) ∧
          (∀ p ∈ U, ∀ y ∈ W, fderiv ℝ (H p) y (1, v p y.1 y.2) = f p y) ∧
          (∀ p ∈ U, ∀ x, (0, x) ∈ W → H p (0, x) = 0) := by
  obtain ⟨U, hp₀, W, hW₀, hWV, G, hG, hHs, hHj, htransport, hanchor⟩ :=
    exists_common_transport_primitive_from hA hI hIconv hzero 0 hzero hJ hV hIJ
      hvs hvj hinit hγ hstay hfs hfj p₀ hx₀
  refine ⟨U, hp₀, W, hW₀, hWV, G, hG, hHs, hHj, htransport, ?_⟩
  intro p hp x hx
  simpa only [intervalIntegral.integral_same] using hanchor p hp x hx

end ParametricODE
