import Continuation.SignatureInducedConnection.Multilinear
import Continuation.SignatureAlternatingSections.All
import Continuation.SignatureHodgeAlgebra.CovectorBasis

/-! The original induced connection on alternating forms, with its normalized projection. -/
noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

def alternating (cov : CovariantDerivative I F V) (k : ℕ) :
    CovariantDerivative I (F [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) where
  toFun a x := ContinuousMultilinearMap.normalizedAlternatizationCLM.comp
    ((Bundle.continuousMultilinearMap.fiberContinuousLinearEquiv (F := F) k
      x).toContinuousLinearMap.comp
      (multilinear cov k (fun y => (a y).toContinuousMultilinearMap) x))
  isCovariantDerivativeOnUniv := by
    constructor
    · intro a b x ha hb hx
      have hc := (multilinear cov k).isCovariantDerivativeOnUniv.add
        ha.alternating_bundle_toMultilinear hb.alternating_bundle_toMultilinear
      ext X v
      change ContinuousMultilinearMap.normalizedAlternatizationCLM
        (multilinear cov k
          ((fun y => (a y).toContinuousMultilinearMap) +
            (fun y => (b y).toContinuousMultilinearMap)) x X) v = _
      rw [hc]
      simp only [add_apply, map_add, ContinuousAlternatingMap.add_apply]
      rfl
    · intro a f x ha hf hx
      have hc := (multilinear cov k).isCovariantDerivativeOnUniv.leibniz
        ha.alternating_bundle_toMultilinear hf
      ext X v
      change ContinuousMultilinearMap.normalizedAlternatizationCLM
        (multilinear cov k (f • (fun y => (a y).toContinuousMultilinearMap)) x X) v = _
      rw [hc]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        map_add, map_smul, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply,
        ContinuousMultilinearMap.normalizedAlternatizationCLM_apply_toContinuousMultilinearMap]
      rfl

theorem alternating_apply (cov : CovariantDerivative I F V) (k : ℕ)
    (a : ∀ x, V x [⋀^Fin k]→L[ℝ] ℝ) (x : M) (X : TangentSpace I x) :
    alternating cov k a x X = ContinuousMultilinearMap.normalizedAlternatizationCLM
      (multilinear cov k (fun y => (a y).toContinuousMultilinearMap) x X) := rfl

private theorem multilinear_map_eq_zero_of_eq
    (cov : CovariantDerivative I F V) (k : ℕ)
    {a : ∀ x, V x [⋀^Fin k]→L[ℝ] ℝ} {x : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, a y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) x)
    (X : TangentSpace I x) (v : Fin k → V x) (i j : Fin k)
    (hv : v i = v j) (hij : i ≠ j) :
    multilinear cov k (fun y => (a y).toContinuousMultilinearMap) x X v = 0 := by
  classical
  choose Z hZ using fun l : Fin k =>
    ContMDiffSection.exists_eq_at (I := I) (F := F) (V := V) (n := (⊤ : ℕ∞)) x (v l)
  let Y := Function.update Z j (Z i)
  have hYx (l : Fin k) : Y l x = v l := by
    by_cases hl : l = j
    · subst l
      simp only [Y, Function.update_self]
      exact (hZ i).trans hv
    · simpa only [Y, Function.update_of_ne hl] using hZ l
  have hYij : Y i = Y j := by simp only [Y, Function.update_of_ne hij, Function.update_self]
  have hvalue (y : M) : Y i y = Y j y := congrArg (fun σ => σ y) hYij
  have hscalar : (fun y => a y (fun l => Y l y)) = fun _ => (0 : ℝ) := by
    funext y
    exact (a y).map_eq_zero_of_eq _ (hvalue y) hij
  let W := cov (fun y => Y i y) x X
  let f : Fin k → ℝ := fun l =>
    a x (Function.update (fun l => Y l x) l (cov (fun y => Y l y) x X))
  have hother (l : Fin k) (hli : l ≠ i) (hlj : l ≠ j) : f l = 0 := by
    apply (a x).map_eq_zero_of_eq _ (i := i) (j := j) _ hij
    simpa only [Function.update_of_ne hli.symm, Function.update_of_ne hlj.symm] using hvalue x
  have hswap :
      Function.update (fun l => Y l x) i W ∘ Equiv.swap i j =
        Function.update (fun l => Y l x) j W := by
    funext l
    by_cases hli : l = i
    · subst l
      simpa only [Function.comp_apply, Equiv.swap_apply_left, Function.update_of_ne hij.symm,
        Function.update_of_ne hij] using (hvalue x).symm
    · by_cases hlj : l = j
      · subst l
        simp only [Function.comp_apply, Equiv.swap_apply_right, Function.update_self]
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hli hlj,
          Function.update_of_ne hli, Function.update_of_ne hlj]
  have hpair : f j + f i = 0 := by
    have h := (a x).toAlternatingMap.map_swap_add
      (Function.update (fun l => Y l x) i W) hij
    rw [hswap] at h
    simpa only [f, W, hYij, ContinuousAlternatingMap.coe_toAlternatingMap] using h
  have hsum : ∑ l, f l = 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hzero : ∑ l ∈ (Finset.univ.erase i).erase j, f l = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      exact hother l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        (Finset.mem_erase.mp hl).1
    rw [hzero, zero_add, hpair]
  have h := multilinear_apply cov k (fun l y => Y l y)
    ha.alternating_bundle_toMultilinear (fun l => (Y l).mdifferentiableAt) X
  change multilinear cov k (fun y => (a y).toContinuousMultilinearMap) x X
    (fun l => Y l x) = mvfderiv (I := I) (fun y => a y (fun l => Y l y)) x X - ∑ l, f l at h
  rw [hscalar, hsum, mvfderiv_const, _root_.zero_apply, sub_zero] at h
  simpa only [hYx] using h

theorem alternating_toMultilinear
    (cov : CovariantDerivative I F V) (k : ℕ)
    {a : ∀ x, V x [⋀^Fin k]→L[ℝ] ℝ} {x : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, a y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) x)
    (X : TangentSpace I x) :
    (alternating cov k a x X).toContinuousMultilinearMap =
      multilinear cov k (fun y => (a y).toContinuousMultilinearMap) x X := by
  let S : V x [⋀^Fin k]→L[ℝ] ℝ :=
    ⟨multilinear cov k (fun y => (a y).toContinuousMultilinearMap) x X,
      fun v i j hv hij => multilinear_map_eq_zero_of_eq cov k ha X v i j hv hij⟩
  have h :=
    ContinuousMultilinearMap.normalizedAlternatizationCLM_apply_toContinuousMultilinearMap S
  exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap h

theorem alternating_apply_of_mdifferentiableAt
    (cov : CovariantDerivative I F V) (k : ℕ)
    {a : ∀ x, V x [⋀^Fin k]→L[ℝ] ℝ} (Y : Fin k → ∀ x, V x) {x : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, a y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) x)
    (hY : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, Y i y⟩ : TotalSpace F V)) x)
    (X : TangentSpace I x) :
    alternating cov k a x X (fun i => Y i x) =
      mvfderiv (I := I) (fun y => a y (fun i => Y i y)) x X -
        ∑ i, a x (Function.update (fun j => Y j x) i (cov (Y i) x X)) := by
  change (alternating cov k a x X).toContinuousMultilinearMap (fun i => Y i x) = _
  rw [alternating_toMultilinear cov k ha X]
  exact multilinear_apply cov k Y ha.alternating_bundle_toMultilinear hY X

instance alternating_contMDiff (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (k : ℕ) :
    ContMDiffCovariantDerivative (alternating cov k) ∞ where
  contMDiff := by
    constructor
    intro a ha
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let : FiniteDimensional ℝ (F [⋀^Fin k]→L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
        (Module.finBasis ℝ F)).finiteDimensional_of_finite
    have ha' := ha.alternating_bundle_toMultilinear
    have hc := (inferInstance : ContMDiffCovariantDerivative (multilinear cov k)
      ∞).contMDiff.contMDiff ha'
    have hglobal := contMDiffOn_univ.mp hc
    apply ContMDiff.contMDiffOn
    apply DifferentialGeometry.Geometry.Connection.Realization.contMDiff_clm_section_of_pointwise
      (I := I) (M := M)
    intro Y
    have h := (hglobal.clm_bundle_apply Y.contMDiff).multilinear_bundle_alternatization
    exact h

end CovariantDerivative
