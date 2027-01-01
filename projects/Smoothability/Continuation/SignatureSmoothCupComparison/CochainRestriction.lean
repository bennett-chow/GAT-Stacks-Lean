import Continuation.SignatureSmoothCupComparison.CupCochain
import Continuation.SignatureRealCupDescent.CupBoundary
import Continuation.SignatureSmoothHomology.SimplexInjection
import Continuation.DeterminantComparison.Topology.SingularToSmoothCohomology

/-! Restriction to the native smooth simplices preserves both Alexander–Whitney factors. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham

/-- The barycentric homeomorphism carries the vertex-shift embedding `Δ^a → Δ^N`
(`v_j ↦ v_{s+j}`) to the topological simplex map induced by `j ↦ j + s`. -/
theorem stdSimplexAffHomeomorph_symm_map_shift {s a N : ℕ} (h : s + a ≤ N)
    (g : Fin (a + 1) → Fin (N + 1)) (hg : ∀ j, (g j : ℕ) = j + s)
    (x : Convexity.StdSimplex ℝ (Fin (a + 1))) :
    (stdSimplexAffHomeomorph N).symm (Convexity.StdSimplex.map g x) =
      ⟨vertexShift s ((stdSimplexAffHomeomorph a).symm x).1,
        vertexShift_mapsTo s h ((stdSimplexAffHomeomorph a).symm x).2⟩ := by
  have hginj : Function.Injective g := fun j j' hjj' =>
    Fin.ext (by have := congrArg Fin.val hjj'; rw [hg, hg] at this; omega)
  apply (stdSimplexAffHomeomorph N).injective
  rw [Homeomorph.apply_symm_apply]
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro m
  change Finsupp.mapDomain g x.weights m =
    baryCoord (vertexShift s ((stdSimplexAffHomeomorph a).symm x).1 : Fin N → ℝ) m
  rw [baryCoord_vertexShift s h]
  have hy : baryCoord ((stdSimplexAffHomeomorph a).symm x).1 = ⇑x.weights := by
    have := congrArg (fun w => ⇑(Convexity.StdSimplex.weights w))
      ((stdSimplexAffHomeomorph a).apply_symm_apply x)
    exact this
  rw [hy]
  have hm := m.isLt
  simp only [shiftTo]
  split_ifs with hms
  · have hgm : g ⟨m - s, hms.2⟩ = m := Fin.ext (by rw [hg]; dsimp only; omega)
    have h2 := Finsupp.mapDomain_apply_of_injective hginj x.weights ⟨m - s, hms.2⟩
    rw [hgm] at h2
    exact h2
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    have h1 := congrArg Fin.val hj
    rw [hg] at h1
    have := j.isLt
    exact hms ⟨by omega, by omega⟩

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- Forgetting smoothness commutes with taking the sub-simplex on consecutive vertices. -/
theorem SmoothSimplex.toSingularSimplex_sub {N : ℕ} (σ : SmoothSimplex I M N) (s a : ℕ)
    (h : s + a ≤ N) :
    (σ.sub s a h).toSingularSimplex = ssetSub σ.toSingularSimplex s a h := by
  apply ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋a⦌)).injective
  apply ContinuousMap.ext
  intro x
  rw [SmoothSimplex.toSSetObjEquiv_toSingularSimplex, ssetSub, SmoothSimplex.toSingularSimplex,
    TopCat.toSSetObjEquiv_symm_naturality, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
    SmoothSimplex.toContinuousSimplex_apply, SmoothSimplex.toContinuousSimplex_apply,
    SmoothSimplex.sub_apply]
  exact congrArg σ.1 (stdSimplexAffHomeomorph_symm_map_shift h
    (⇑(ConcreteCategory.hom (SimplexCategory.subinterval s a h))) (fun _ => rfl) x).symm

/-- Restriction to smooth simplices preserves the Alexander–Whitney cup product. -/
theorem cupTo_singularToSmoothCochain (p q N : ℕ) (hN : p + q = N)
    (f : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) p)
    (g : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) q) :
    cupTo N hN (singularToSmoothCochain I M p f) (singularToSmoothCochain I M q g) =
      singularToSmoothCochain I M N (ssetCupTo N hN f g) := by
  funext σ
  rw [cupTo_apply, singularToSmoothCochain_apply, singularToSmoothCochain_apply,
    singularToSmoothCochain_apply, ssetCupTo_apply, SmoothSimplex.toSingularSimplex_sub,
    SmoothSimplex.toSingularSimplex_sub]

/-- Every cochain on smooth simplices extends to a function on all continuous simplices. -/
theorem singularToSmoothCochain_surjective (k : ℕ) :
    Function.Surjective (singularToSmoothCochain I M k) :=
  (SmoothSimplex.toSingularSimplex_injective (I := I) (M := M) (k := k)).surjective_comp_right

end IndexTheory.DeRham
