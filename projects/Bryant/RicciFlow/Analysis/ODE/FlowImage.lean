/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ParametricInverseOnImage
import RicciFlow.Analysis.ODE.TransportChart
import RicciFlow.Analysis.ODE.FlowInjectivity

/-!
# The canonical inverse on the full image of a controlled ODE family

Actual ODE uniqueness gives injectivity and the variational equation gives
invertibility of every spatial flow differential. Thus the entire controlled
joint image is open and its canonical inverse has jointly continuous jets.
This is a coordinate tube theorem, not an assertion of maximal trajectory
existence or of coverage by a geometrically specified family of tubes.
-/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff

namespace ParametricODE

/-- The full controlled image of an actual smooth ODE family with identity
initial data has a canonical smooth inverse, including both actual inverse
laws. Every inverse jet is jointly continuous in the topological parameter.
The source and image may be proper open subsets of spacetime. -/
theorem invFunOn_transportMap_smoothOn_image {P X : Type*}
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
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V) :
    let Φ : P → (ℝ × X) → (ℝ × X) := fun p z => (z.1, γ p z.2 z.1)
    let Ω : P → Set (ℝ × X) := fun p => Φ p '' (I ×ˢ A)
    let G : P → (ℝ × X) → (ℝ × X) := fun p => Function.invFunOn (Φ p) (I ×ˢ A)
    IsOpen {q : P × (ℝ × X) | q.2 ∈ Ω q.1} ∧
      (∀ p, ContDiffOn ℝ ∞ (G p) (Ω p)) ∧
      (∀ j, ContinuousOn (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (G q.1) q.2)
        {q | q.2 ∈ Ω q.1}) ∧
      (∀ p, ∀ y ∈ Ω p, G p y ∈ I ×ˢ A ∧
        (G p y).1 = y.1 ∧ γ p (G p y).2 (G p y).1 = y.2) ∧
      (∀ p, ∀ z ∈ I ×ˢ A, G p (Φ p z) = z) := by
  let Φ : P → (ℝ × X) → (ℝ × X) := fun p z => (z.1, γ p z.2 z.1)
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
  have hΦinj (p : P) : InjOn (Φ p) (I ×ˢ A) := by
    apply injOn_transportMap hI hIconv.ordConnected hJ hV ((hvs p).of_le (by simp))
      (hγ p) (fun w hw t ht => ⟨hIJ ht, hstay p w hw t ht⟩) hzero
    intro a ha b hb he
    simpa only [hinit p a ha, hinit p b hb] using he
  have hΦinv (p : P) (z : ℝ × X) (hz : z ∈ I ×ˢ A) :
      (fderiv ℝ (Φ p) z).IsInvertible := by
    obtain ⟨C, hC⟩ := isInvertible_fderiv_solution hA hI hIconv hzero hJ hV hIJ
      (hvs p) (hinit p) (hγ p) (hstay p) hz.2 hz.1
    let B := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd C
      (ContinuousLinearMap.toSpanSingleton ℝ (v p z.1 (γ p z.2 z.1)))
    have hd : HasFDerivAt (Φ p) B.toContinuousLinearMap z := by
      apply hasFDerivAt_transportMap_of_equiv
      · exact ((hgs p).contDiffAt ((hI.prod hA).mem_nhds hz)).differentiableAt (by simp)
      · have hs := (hgs p).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun _ hx => ⟨hz.1, hx⟩)
        rw [hC]
        exact ((hs.contDiffAt (hA.mem_nhds hz.2)).differentiableAt (by simp)).hasFDerivAt
      · exact hγ p z.2 hz.2 z.1 hz.1
    exact ⟨B, hd.fderiv.symm⟩
  obtain ⟨ho, hs, hj, hr, hl, _⟩ := ParametricInverse.invFunOn_smoothOn_joint_image
    Φ (hI.prod hA) hΦs hΦj hΦinj hΦinv
  refine ⟨ho, hs, hj, ?_, hl⟩
  intro p y hy
  have h := hr p y hy
  refine ⟨h.1, ?_, ?_⟩
  · simpa only [Φ] using congrArg (fun z : ℝ × X => z.1) h.2
  · exact congrArg (fun z : ℝ × X => z.2) h.2

end ParametricODE
