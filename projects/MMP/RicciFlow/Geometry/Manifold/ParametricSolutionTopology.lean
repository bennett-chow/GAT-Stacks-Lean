/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.ParametricRegularity
import RicciFlow.Geometry.Manifold.SmoothOpenDomainMapContinuity

/-! Actual ODE solution maps in the smooth topology, with arbitrary parameter filters. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace ParametricODE

/-- The fixed open product of the time and initial-data domains. -/
def solutionDomain {W : Type*} [TopologicalSpace W]
    (A : TopologicalSpace.Opens W) (I : TopologicalSpace.Opens ℝ) :
    TopologicalSpace.Opens (ℝ × W) :=
  ⟨(I : Set ℝ) ×ˢ (A : Set W), I.isOpen.prod A.isOpen⟩

universe u v
variable {P : Type v} {W X : Type u}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (A : TopologicalSpace.Opens W) (I J : TopologicalSpace.Opens ℝ)
  (V : TopologicalSpace.Opens X)
  (hIconv : Convex ℝ (I : Set ℝ)) (hzero : (0 : ℝ) ∈ I) (hIJ : I ≤ J)
  {v : P → ℝ → X → X}
  (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) ((J : Set ℝ) ×ˢ V))
  {a : P → W → X} (has : ∀ p, ContDiffOn ℝ ∞ (a p) A)
  {γ : P → W → ℝ → X}
  (hinit : ∀ p w, w ∈ A → γ p w 0 = a p w)
  (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
  (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V)


/-- The actual solution, bundled on its fixed open time and initial-data domain. -/
def solutionMap (p : P) :
    C^∞⟮𝓘(ℝ, ℝ × W), (solutionDomain A I); 𝓘(ℝ, X), V⟯ :=
  SmoothManifoldMapTopology.ofContDiffOnCross (solutionDomain A I) V
    (fun q => γ p q.2 q.1)
    (contDiffOn_solution A.isOpen I.isOpen hIconv hzero J.isOpen V.isOpen hIJ
      hvs has hinit hγ hstay p)
    (fun q hq => hstay p q.2 hq.2 q.1 hq.1)

omit [FiniteDimensional ℝ W] in
/-- The smooth-map carrier has the original solution values, with no replacement flow. -/
@[simp]
theorem solutionMap_apply (p : P) (q : (solutionDomain A I)) :
    (solutionMap A I J V hIconv hzero hIJ hvs has hinit hγ hstay p q : X) =
      γ p q.val.2 q.val.1 := rfl

variable [TopologicalSpace P]
  (hvj : ∀ j, ContinuousOn
    (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
    (univ ×ˢ ((J : Set ℝ) ×ˢ V)))
  (haj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (a q.1) q.2)
    (univ ×ˢ A))

include hvj haj

/-- The constructed solution family is continuous in the full smooth-map topology. -/
theorem continuous_solutionMap :
    Continuous[_, SmoothManifoldMapTopology.topology]
      (solutionMap A I J V hIconv hzero hIJ hvs has hinit hγ hstay) := by
  apply SmoothManifoldMapTopology.continuous_ofContDiffOnCross
  intro j
  have h := continuousOn_iteratedFDeriv_solution A.isOpen I.isOpen hIconv hzero
    J.isOpen V.isOpen hIJ hvs hvj has haj hinit hγ hstay j
  exact h.comp_continuous (continuous_id.prodMap continuous_subtype_val)
    (fun q => ⟨mem_univ _, q.2.property⟩)

/-- Continuous reparameterization preserves the actual solution family in every smooth order. -/
theorem continuous_solutionMap_comp {Q : Type*} [TopologicalSpace Q]
    {f : Q → P} (hf : Continuous f) :
    Continuous[_, SmoothManifoldMapTopology.topology]
      (fun q => solutionMap A I J V hIconv hzero hIJ hvs has hinit hγ hstay (f q)) := by
  let := SmoothManifoldMapTopology.topology (E := ℝ × W) (M := solutionDomain A I)
    (F := X) (N := V)
  exact (continuous_solutionMap A I J V hIconv hzero hIJ hvs has hinit hγ hstay hvj haj).comp hf

/-- Every parameter filter, including the bottom filter, gives convergence in all smooth orders. -/
theorem tendsto_solutionMap {ι : Type*} {l : Filter ι} {p : ι → P} {p₀ : P}
    (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun i => solutionMap A I J V hIconv hzero hIJ hvs has hinit hγ hstay (p i)) l
      (@nhds _ SmoothManifoldMapTopology.topology
        (solutionMap A I J V hIconv hzero hIJ hvs has hinit hγ hstay p₀)) := by
  let := SmoothManifoldMapTopology.topology (E := ℝ × W) (M := solutionDomain A I)
    (F := X) (N := V)
  have hc := continuous_solutionMap A I J V hIconv hzero hIJ hvs has hinit hγ hstay hvj haj
  exact (hc.tendsto p₀).comp hp

end ParametricODE
