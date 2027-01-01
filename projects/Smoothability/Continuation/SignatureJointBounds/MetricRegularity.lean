import Continuation.SignatureCurvaturePotential.InnerRegularity
import Continuation.SignatureInducedConnection.BundleCurry

/-! Joint regularity of the original tensor metric along arbitrary smooth base maps. -/
noncomputable section
open Bundle Riemannian.Tensor Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

private theorem inner0S_eq_chart_contraction (g : SmoothRiemannianMetric I M)
    (a x : M) (hx : x ∈ (chartAt H a).source) (s : ℕ) (A B : Tensor0SSpace s I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner0S g x s A B =
      ∑ u : Fin s → Fin (Module.finrank ℝ E), ∑ v : Fin s → Fin (Module.finrank ℝ E),
        (∏ k, chartInvGramMatrix (I := I) a x (u k) (v k)) *
          A (fun k => chartLocalFrame (I := I) a (u k) x) *
          B (fun k => chartLocalFrame (I := I) a (v k) x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := trivializationAt E (TangentSpace I) a
  have hxe : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  let b := e.basisAt (Module.finBasis ℝ E) hxe
  have hb (i : Fin (Module.finrank ℝ E)) : b i = chartLocalFrame (I := I) a i x :=
    (chartLocalFrame_apply_of_mem_chart_source a hx i).symm
  have hinner (v w : TangentSpace I x) : inner ℝ v w = g.inner x v w := rfl
  have hi : MetricInverseInBasis g x b (chartInvGramMatrix (I := I) a x) := by
    intro i j
    have hleft := congrFun (congrFun (chartInvGramMatrix_mul_chartGramMatrix (I := I) a hx) i) j
    have hright := congrFun (congrFun (chartGramMatrix_mul_chartInvGramMatrix (I := I) a hx) i) j
    constructor
    · simpa only [Matrix.mul_apply, Matrix.one_apply, chartGramMatrix_apply, hinner, hb]
        using hleft
    · simpa only [Matrix.mul_apply, Matrix.one_apply, chartGramMatrix_apply, hinner, hb]
        using hright
  rw [inner0S_eq_coord g x s b _ hi]
  simp only [coordInner0S, tensor0SComponent, hb]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private theorem tensor_apply_within {m : WithTop ℕ∞} {k : ℕ} {b : P → M}
    {A : ∀ p, Tensor0SSpace k I (b p)} {W : Fin k → ∀ p, TangentSpace I (b p)}
    {U : Set P} {p : P}
    (hA : ContMDiffWithinAt IP (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) m
      (fun z => TotalSpace.mk' (Tensor0SModel k ℝ E) (b z) (A z)) U p)
    (hW : ∀ i, ContMDiffWithinAt IP I.tangent m
      (fun z => TotalSpace.mk' E (b z) (W i z)) U p) :
    ContMDiffWithinAt IP 𝓘(ℝ, ℝ) m (fun z => A z (fun i => W i z)) U p := by
  induction k with
  | zero =>
    have h := (contMDiffWithinAt_multilinear_bundle_zero.mp hA).2
    convert h using 1
    funext z
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have h := ih (hA.multilinear_bundle_curry_left.clm_bundle_apply (hW 0))
      (fun i => hW i.succ)
    convert h using 1
    funext z
    change A z (fun i => W i z) = A z (Fin.cons (W 0 z) (fun i => W i.succ z))
    exact congrArg (A z) (Fin.cons_self_tail (fun i => W i z)).symm

/-- The original tensor metric preserves joint regularity of sections along any base map,
including on nonopen parameter sets and in tensor degree zero. -/
theorem contMDiffWithinAt_inner0S_bundle {m : WithTop ℕ∞} [ENat.LEInfty m] {k : ℕ}
    (g : SmoothRiemannianMetric I M) {b : P → M}
    {A B : ∀ p, Tensor0SSpace k I (b p)} {U : Set P} {p : P}
    (hA : ContMDiffWithinAt IP (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) m
      (fun z => TotalSpace.mk' (Tensor0SModel k ℝ E) (b z) (A z)) U p)
    (hB : ContMDiffWithinAt IP (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) m
      (fun z => TotalSpace.mk' (Tensor0SModel k ℝ E) (b z) (B z)) U p) :
    ContMDiffWithinAt IP 𝓘(ℝ, ℝ) m (fun z => inner0S g (b z) k (A z) (B z)) U p := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hb : ContMDiffWithinAt IP I m b U p := (contMDiffWithinAt_totalSpace.mp hA).1
  let e := trivializationAt E (TangentSpace I) (b p)
  have hbase : e.baseSet ∈ 𝓝 (b p) :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) (b p))
  have hframe (i : Fin (Module.finrank ℝ E)) :
      ContMDiffWithinAt IP I.tangent m
        (fun z => TotalSpace.mk' E (b z) (chartLocalFrame (I := I) (b p) i (b z))) U p :=
    (((contMDiffOn_chartLocalFrame (n := ∞) (b p) i).contMDiffAt hbase).of_le
      ENat.LEInfty.out).comp_contMDiffWithinAt p hb
  have hinv (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffWithinAt IP 𝓘(ℝ) m
        (fun z => chartInvGramMatrix (I := I) (b p) (b z) i j) U p :=
    (((contMDiffOn_chartInvGramMatrix_entry (n := ∞) (b p) i j).contMDiffAt hbase).of_le
      ENat.LEInfty.out).comp_contMDiffWithinAt p hb
  have hsum : ContMDiffWithinAt IP 𝓘(ℝ) m
      (fun z => ∑ u : Fin k → Fin (Module.finrank ℝ E),
        ∑ v : Fin k → Fin (Module.finrank ℝ E),
          (∏ i, chartInvGramMatrix (I := I) (b p) (b z) (u i) (v i)) *
            A z (fun i => chartLocalFrame (I := I) (b p) (u i) (b z)) *
            B z (fun i => chartLocalFrame (I := I) (b p) (v i) (b z))) U p := by
    apply contMDiffWithinAt_finsetSum
    intro u _
    apply contMDiffWithinAt_finsetSum
    intro v _
    have hprod := contMDiffWithinAt_finsetProd
      fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hinv (u i) (v i)
    exact (hprod.mul (tensor_apply_within hA (fun i => hframe (u i)))).mul
      (tensor_apply_within hB (fun i => hframe (v i)))
  apply hsum.congr_of_eventuallyEq
  · filter_upwards [hb.continuousWithinAt.eventually
      ((chartAt H (b p)).open_source.mem_nhds (mem_chart_source H (b p)))] with z hz
    exact inner0S_eq_chart_contraction g (b p) (b z) hz k (A z) (B z)
  · exact inner0S_eq_chart_contraction g (b p) (b p) (mem_chart_source H (b p)) k (A p) (B p)

/-- The original tensor inner product of jointly smooth bundle-valued maps is jointly smooth
on their common domain, with no product or openness requirement on that domain. -/
theorem contMDiffOn_inner0S_bundle {m : WithTop ℕ∞} [ENat.LEInfty m] {k : ℕ}
    (g : SmoothRiemannianMetric I M) {b : P → M}
    {A B : ∀ p, Tensor0SSpace k I (b p)} {U : Set P}
    (hA : ContMDiffOn IP (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) m
      (fun z => TotalSpace.mk' (Tensor0SModel k ℝ E) (b z) (A z)) U)
    (hB : ContMDiffOn IP (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) m
      (fun z => TotalSpace.mk' (Tensor0SModel k ℝ E) (b z) (B z)) U) :
    ContMDiffOn IP 𝓘(ℝ, ℝ) m (fun z => inner0S g (b z) k (A z) (B z)) U :=
  fun p hp => contMDiffWithinAt_inner0S_bundle g (hA p hp) (hB p hp)

end DifferentialGeometry.Tensor0SBundle
