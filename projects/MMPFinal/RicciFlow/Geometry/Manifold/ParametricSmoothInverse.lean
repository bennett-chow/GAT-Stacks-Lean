/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ParametricInverse
import RicciFlow.Geometry.Manifold.SmoothOpenDomainMapTopology

/-! Common-image smooth inverse families with genuine bundled smooth-map continuity. -/
noncomputable section
open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace ParametricInverse

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace P]

/-- Forward spatial smoothness and continuous jets produce one common smooth inverse family.
The domain is chosen before every derivative order, and the bundled family is tied to the actual
inverse function. Parameters need no separation or differentiable structure. -/
theorem exists_common_smooth_inverse (F : P → E → E) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) (p₀ : P) (hF : ∀ p, ContDiffOn ℝ ∞ (F p) Ω)
    (hjet : ∀ j, ContinuousOn
      (fun q : P × E => iteratedFDeriv ℝ j (F q.1) q.2) (univ ×ˢ Ω))
    (A : E ≃L[ℝ] E) (hA : fderiv ℝ (F p₀) a = A.toContinuousLinearMap) :
    ∃ r > 0, ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧ closedBall a (2 * r) ⊆ Ω ∧
      ∃ V : TopologicalSpace.Opens E, (V : Set E) = target A (F p₀ a) r ∧ F p₀ a ∈ V ∧
        (∀ p ∈ U, ‖A.symm (F p a - F p₀ a)‖ < r / 8) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a (2 * r),
          ‖ContinuousLinearMap.id ℝ E -
            A.symm.toContinuousLinearMap.comp (fderiv ℝ (F p) x)‖ ≤ (1 / 2 : ℝ)) ∧
        ∃ G : P → E → E,
          ContinuousOn (Function.uncurry G) ((U : Set P) ×ˢ (V : Set E)) ∧
          (∀ p ∈ U, ContDiffOn ℝ ∞ (G p) V) ∧
          (∀ j, Continuous (fun q : U × V => iteratedFDeriv ℝ j (G q.1) q.2)) ∧
          (∀ p ∈ U, ∀ y ∈ V, G p y ∈ ball a (r / 2) ∧ F p (G p y) = y ∧
            ∀ x ∈ closedBall a r, F p x = y → G p y = x) ∧
          (∀ p ∈ U, ∀ x ∈ ball a r,
            F p x ∈ V → G p (F p x) = x) ∧
          (∀ p ∈ U, (V : Set E) ⊆ F p '' ball a r) ∧
          (∀ p ∈ U, ∀ y ∈ V,
            fderiv ℝ (G p) y = (fderiv ℝ (F p) (G p y)).inverse) ∧
          (∀ p ∈ U, ∀ x ∈ closedBall a (2 * r),
            (fderiv ℝ (F p) x).IsInvertible ∧
              ‖(fderiv ℝ (F p) x).inverse‖ ≤
                ‖A.symm.toContinuousLinearMap‖ / (1 - (1 / 2 : ℝ))) ∧
          ∃ g : U → C^∞⟮𝓘(ℝ, E), V; 𝓘(ℝ, E),
              (⟨ball a r, isOpen_ball⟩ : TopologicalSpace.Opens E)⟯,
            Continuous[_, SmoothManifoldMapTopology.topology] g ∧
              ∀ p y, (g p y : E) = G p y := by
  have hvalue : ContinuousOn (Function.uncurry F) (univ ×ˢ Ω) := by
    simpa only [Function.uncurry_def, Function.comp_def, iteratedFDeriv_zero_apply] using
      (continuous_eval_const (0 : Fin 0 → E)).comp_continuousOn (hjet 0)
  have hderiv : ContinuousOn (fun q : P × E => fderiv ℝ (F q.1) q.2) (univ ×ˢ Ω) := by
    apply ((continuousMultilinearCurryFin1 ℝ E E).continuous.comp_continuousOn (hjet 1)).congr
    intro q _
    ext v
    simp
  obtain ⟨r, hr, U₀, hU, hp₀, hball, hV, hy₀, hcenter, hbound, G, hcont, hspec,
    hleft, hcover, hderivbound⟩ := exists_common_inverse F hΩ ha p₀
      (fun p x hx => ((hF p).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      hvalue hderiv A hA
  let U : TopologicalSpace.Opens P := ⟨U₀, hU⟩
  let V : TopologicalSpace.Opens E := ⟨target A (F p₀ a) r, hV⟩
  let W : TopologicalSpace.Opens E := ⟨ball a r, isOpen_ball⟩
  have hW : (W : Set E) ⊆ closedBall a (2 * r) :=
    fun _ hx => (closedBall_subset_closedBall (by linarith : r ≤ 2 * r))
      (ball_subset_closedBall hx)
  let F₀ : U → E → E := fun p => F p
  let G₀ : U → E → E := fun p => G p
  have hFs (p : U) : ContDiffOn ℝ ∞ (F₀ p) W :=
    (hF p).mono (fun _ hx => hball (hW hx))
  have hGc : Continuous (fun q : U × V => G₀ q.1 q.2) :=
    hcont.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      (fun q => ⟨q.1.property, q.2.property⟩)
  have hmap (p : U) : MapsTo (G₀ p) V W := by
    intro y hy
    exact (ball_subset_ball (by linarith : r / 2 ≤ r)) (hspec p p.property y hy).1
  have hright (p : U) (y : E) (hy : y ∈ V) : F₀ p (G₀ p y) = y :=
    (hspec p p.property y hy).2.1
  have hinv (p : U) (x : E) (hx : x ∈ W) : (fderiv ℝ (F₀ p) x).IsInvertible :=
    (hderivbound p p.property x (hW hx)).1
  have hFj (j : ℕ) : Continuous (fun q : U × W => iteratedFDeriv ℝ j (F₀ q.1) q.2) :=
    (hjet j).comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      (fun q => ⟨mem_univ _, hball (hW q.2.property)⟩)
  have hGs := contDiffOn_of_rightInverse W.isOpen V.isOpen hFs hGc hmap hright hinv
  have hGj := continuous_iteratedFDeriv_of_rightInverse
    W.isOpen V.isOpen hFs hGc hmap hright hinv hFj
  let g : U → C^∞⟮𝓘(ℝ, E), V; 𝓘(ℝ, E), W⟯ :=
    fun p => SmoothManifoldMapTopology.ofContDiffOn V W (G₀ p) (hGs p) (hmap p)
  have hg : Continuous[_, SmoothManifoldMapTopology.topology] g :=
    continuous_inverse_branch W V hFs hGc hmap hright hinv hFj
  refine ⟨r, hr, U, hp₀, hball, V, rfl, hy₀, hcenter, hbound, G, hcont,
    ?_, hGj, hspec, hleft, hcover, ?_, hderivbound, g, hg, fun _ _ => rfl⟩
  · intro p hp
    exact hGs ⟨p, hp⟩
  · intro p hp y hy
    exact fderiv_of_rightInverse W.isOpen V.isOpen hFs hGc hmap hright hinv ⟨p, hp⟩ hy

end ParametricInverse
