import IndexTheory.Index.ConeEndBoundary
import IndexTheory.Index.ActualLinkTopEvaluationConsumer
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldCompactHomology
import Mathlib.Tactic.Linter

/-!
# No oriented manifold has a proper cone end on the actual link carrying the Hopf class

Let `K` be a complex vector space with `dim_ℂ K = m + 1`, and let `CircleQuotient K` be the
actual reducible link with its original weight-one Hopf class `hopfClass K`.

Suppose a Hausdorff space `X` has a proper cone end `e : (0,1) × CircleQuotient K → X`:
- `e` is an open embedding;
- `e((0,3/4] × CircleQuotient K)` is closed.

Suppose also that `w ∈ H_{2m+1}(X, e((0,1/2) × CircleQuotient K))` restricts to a generator
of the local homology at every point outside the end region.

Then the Hopf class does not extend over `X` through the slice `y ↦ e(1/4, y)`:
- For `m ≥ 1`, the connecting image of `w` is the slice image of a fundamental class of
  the link (B02, from `ConeEndBoundary`), and the top cap power of the Hopf class is `±1`
  on it (B01).
- For `m = 0`, no such `w` exists at all.

The relative class `w` exists whenever `X` is a topological manifold with a locally
realized orientation and the complement of the end region is compact
(`exists_relativeFundamentalClass`, from the pinned Hatcher-type compact-class theorem).

This is the topological core of the moduli-space nonpositivity argument, with `X` the
irreducible quotient and `e` the cone chart around the reducible point. Constructing that
`X`, its orientation, its compactness, the cone chart and the extension of the retained
line class remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ActualLinkConeEndConsumer
open Set Topology DifferentialGeometry.Topology DifferentialGeometry.ProjectiveSpace
open IndexTheory.Donaldson IndexTheory.Donaldson.ComplexProjectiveLink
open IndexTheory.Index.ComplexProjectiveHomology IndexTheory.Index.ActualProjectiveLinkHomologyConsumer
open IndexTheory.Index.ActualLinkTopEvaluationConsumer IndexTheory.Index.ConeEndBoundary

section ProjectionMatrix

/-- The sum of squared moduli of the coordinates. -/
def sumNormSq {m : ℕ} (v : Fin (m + 1) → ℂ) : ℝ := ∑ l, Complex.normSq (v l)

theorem sumNormSq_pos {m : ℕ} {v : Fin (m + 1) → ℂ} (hv : v ≠ 0) : 0 < sumNormSq v := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨l, Finset.mem_univ _, Complex.normSq_pos.2 hl⟩

/-- The orthogonal projection onto the line of `v`, as a matrix `v vᴴ / |v|²`. -/
def projMatrix {m : ℕ} (v : Fin (m + 1) → ℂ) : Fin (m + 1) → Fin (m + 1) → ℂ :=
  fun i k => v i * starRingEnd ℂ (v k) / (sumNormSq v : ℂ)

theorem projMatrix_smul {m : ℕ} {t : ℂ} (ht : t ≠ 0) (v : Fin (m + 1) → ℂ) :
    projMatrix (t • v) = projMatrix v := by
  funext i k
  have hs : sumNormSq (t • v) = Complex.normSq t * sumNormSq v := by
    simp only [sumNormSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]
  have hN : (Complex.normSq t : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 ht).ne'
  simp only [projMatrix, Pi.smul_apply, smul_eq_mul, map_mul, hs, Complex.ofReal_mul]
  rw [show t * v i * (starRingEnd ℂ t * starRingEnd ℂ (v k)) =
      (Complex.normSq t : ℂ) * (v i * starRingEnd ℂ (v k)) by
    rw [← Complex.mul_conj]; ring]
  exact mul_div_mul_left _ _ hN

/-- The projection matrix of a point of `CP m`. -/
def projPoint (m : ℕ) : CP m → Fin (m + 1) → Fin (m + 1) → ℂ :=
  Projectivization.lift (fun v => projMatrix v.1) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t (h : a = t • b)
    subst h
    have ht : t ≠ 0 := fun h0 => ha (by rw [h0, zero_smul])
    exact projMatrix_smul ht b)

theorem projPoint_mk (m : ℕ) (v : Fin (m + 1) → ℂ) (hv : v ≠ 0) :
    projPoint m (Projectivization.mk ℂ v hv) = projMatrix v := rfl

theorem continuous_projPoint (m : ℕ) : Continuous (projPoint m) := by
  apply (isQuotientMap_mk' ℂ (Fin (m + 1) → ℂ)).continuous_iff.2
  refine continuous_pi fun i => continuous_pi fun k => ?_
  change Continuous fun v : {v : Fin (m + 1) → ℂ // v ≠ 0} =>
    v.1 i * starRingEnd ℂ (v.1 k) / (sumNormSq v.1 : ℂ)
  refine (((continuous_apply i).comp continuous_subtype_val).mul
    (Complex.continuous_conj.comp ((continuous_apply k).comp continuous_subtype_val))).div
      (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun l _ =>
        Complex.continuous_normSq.comp ((continuous_apply l).comp continuous_subtype_val))) ?_
  intro v
  exact_mod_cast (sumNormSq_pos v.2).ne'

theorem projPoint_injective (m : ℕ) : Function.Injective (projPoint m) := by
  intro p q hpq
  induction p using Projectivization.ind with
  | h v hv =>
  induction q using Projectivization.ind with
  | h w hw =>
  rw [projPoint_mk, projPoint_mk] at hpq
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  simp only [Pi.zero_apply] at hk
  have hSv : (sumNormSq v : ℂ) ≠ 0 := by exact_mod_cast (sumNormSq_pos hv).ne'
  have hSw : (sumNormSq w : ℂ) ≠ 0 := by exact_mod_cast (sumNormSq_pos hw).ne'
  have hentry (i : Fin (m + 1)) := congrFun (congrFun hpq i) k
  simp only [projMatrix] at hentry
  have hck : starRingEnd ℂ (v k) ≠ 0 := by simpa using hk
  have hwk : w k ≠ 0 := by
    intro h0
    have h := hentry k
    rw [h0, map_zero, zero_mul, zero_div, div_eq_zero_iff] at h
    rcases h with h | h
    · exact mul_ne_zero hk hck h
    · exact hSv h
  have hcw : starRingEnd ℂ (w k) ≠ 0 := by simpa using hwk
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(starRingEnd ℂ (w k) / sumNormSq w) / (starRingEnd ℂ (v k) / sumNormSq v), ?_⟩
  funext i
  have h := hentry i
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at h ⊢
  linear_combination -h

/-- The real part of the trace. -/
def traceRe (m : ℕ) : (Fin (m + 1) → Fin (m + 1) → ℂ) →L[ℝ] ℝ :=
  ∑ i : Fin (m + 1), Complex.reCLM.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Fin (m + 1) → ℂ) i))

theorem traceRe_apply (m : ℕ) (x : Fin (m + 1) → Fin (m + 1) → ℂ) :
    traceRe m x = ∑ i, (x i i).re := by
  simp [traceRe]

theorem traceRe_projPoint (m : ℕ) (p : CP m) : traceRe m (projPoint m p) = 1 := by
  induction p using Projectivization.ind with
  | h v hv =>
  rw [projPoint_mk, traceRe_apply]
  have hS := (sumNormSq_pos hv).ne'
  simp only [projMatrix, Complex.div_ofReal_re, Complex.mul_conj, Complex.ofReal_re]
  rw [← Finset.sum_div]
  exact div_self hS

end ProjectionMatrix

section Link
variable (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]

/-- The actual link embedded in the trace-one hyperplane by projection matrices. -/
def linkEmbedding (m : ℕ) (hm : Module.finrank ℂ K = m + 1) :
    C(CircleQuotient K, Fin (m + 1) → Fin (m + 1) → ℂ) :=
  ⟨projPoint m ∘ linkHomeomorph K m hm, (continuous_projPoint m).comp (linkHomeomorph K m hm).continuous⟩

theorem linkEmbedding_injective (m : ℕ) (hm : Module.finrank ℂ K = m + 1) :
    Function.Injective (linkEmbedding K m hm) :=
  (projPoint_injective m).comp (linkHomeomorph K m hm).injective

theorem traceRe_linkEmbedding (m : ℕ) (hm : Module.finrank ℂ K = m + 1) (y : CircleQuotient K) :
    traceRe m (linkEmbedding K m hm y) = 1 :=
  traceRe_projPoint m _

theorem compactSpace_link (m : ℕ) (hm : Module.finrank ℂ K = m + 1) : CompactSpace (CircleQuotient K) :=
  (linkHomeomorph K m hm).symm.compactSpace

theorem nonempty_link (m : ℕ) (hm : Module.finrank ℂ K = m + 1) : Nonempty (CircleQuotient K) :=
  ⟨(linkHomeomorph K m hm).symm (Classical.arbitrary _)⟩

theorem pathConnectedSpace_link (hm : Module.finrank ℂ K = 0 + 1) : PathConnectedSpace (CircleQuotient K) := by
  have huniq : ∀ p q : CP 0, p = q := fun p q =>
    (homeomorphMap (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)).injective (Subsingleton.elim _ _)
  have : PathConnectedSpace (CP 0) :=
    { nonempty := ⟨Projectivization.mk ℂ (fun _ => (1 : ℂ)) (by
          intro h; have := congrFun h 0; simp at this)⟩
      joined := fun x y => by rw [huniq x y] }
  exact (linkHomeomorph K 0 hm).symm.surjective.pathConnectedSpace (linkHomeomorph K 0 hm).symm.continuous

/-- **Whole-boundary contradiction on a proper cone end.** If the Hopf class of the actual
link extends over `X` through the quarter slice of a proper cone end, then no relative
fundamental class of `(X, e((0,1/2) × link))` exists. -/
theorem no_hopf_cone_end (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {X : Type} [TopologicalSpace X] [T2Space X]
    (e : C(Ioo (0 : ℝ) 1 × CircleQuotient K, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4}))
    (w : integralRelativeHomology (2 * m + 1) (endSet e (1 / 2)))
    (hw : ∀ x (hx : x ∉ endSet e (1 / 2)), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (2 * m + 1) (ContinuousMap.id X) (endSet_mapsTo_point e hx) w))
    (a : IntegralH2 X)
    (ha : integralSingularCohomologyMap 2 ((singularSubspaceInclusion (endSet e (1 / 2))).comp (slice e)) a =
      hopfClass K) : False := by
  have := compactSpace_link K m hm
  have := nonempty_link K m hm
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have := pathConnectedSpace_link K hm
    exact false_of_degree_zero (traceRe 0) (linkEmbedding K 0 hm) (traceRe_linkEmbedding K 0 hm)
      (linkEmbedding_injective K 0 hm) e he hclosed w hw
  · obtain ⟨-, c₀, hc₀⟩ := actual_link_homology K m hm
    obtain ⟨c, hc, hwc⟩ := connecting_eq_slice (traceRe m) (linkEmbedding K m hm)
      (traceRe_linkEmbedding K m hm) (linkEmbedding_injective K m hm) e he hclosed
      (by omega : 2 * m ≠ 0) hc₀ w hw
    exact actual_link_not_connecting K m hm (endSet e (1 / 2)) (slice e) a ha hc w hwc

/-- A locally realized orientation of a manifold `X` gives a relative fundamental class
of `(X, A)` whenever the complement of `A` is compact. -/
theorem exists_relativeFundamentalClass {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    (n : ℕ) (hn : Module.finrank ℝ E ≤ n) (μ : ∀ x : X, integralLocalHomology n x)
    (hμ : ∀ x, Function.Bijective (fun z : ℤ => z • μ x))
    (hlocal : ∀ x : X, ∃ L : Set X, IsCompact L ∧ x ∈ interior L ∧
      ∃ b : integralRelativeHomology n Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show Lᶜ ⊆ ({y}ᶜ : Set X) from compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) b = μ y)
    (A : Set X) (hA : IsCompact Aᶜ) :
    ∃ w : integralRelativeHomology n A, ∀ x (hx : x ∉ A), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A ({x}ᶜ : Set X) from fun x' hx' hxx => by
          simp only [ContinuousMap.id_apply, mem_singleton_iff] at hxx
          exact hx (hxx ▸ hx')) w) := by
  obtain ⟨b, hb, -⟩ := exists_unique_compact_class_of_locally_realized_family (E := E) n hn Aᶜ hA μ
    (fun x _ => by
      obtain ⟨L, hL, hxL, c, hc⟩ := hlocal x
      exact ⟨L, hL, hxL, c, fun y hy => hc y hy.2⟩)
  have hAA : MapsTo (ContinuousMap.id X) Aᶜᶜ A := fun x hx => by simpa using hx
  refine ⟨integralRelativeHomologyMap n (ContinuousMap.id X) hAA b, fun x hx => ?_⟩
  rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
  have h := hb x hx
  convert hμ x using 3
  exact h

/-- **Topological core of the moduli nonpositivity argument.** A Hausdorff topological
`(2m+1)`-manifold with a locally realized orientation cannot have a proper cone end on the
actual link `CircleQuotient K` (`dim_ℂ K = m + 1`) with compact complement, over which the
original Hopf class extends. -/
theorem no_oriented_hopf_cone_end (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] (hE : Module.finrank ℝ E = 2 * m + 1)
    (μ : ∀ x : X, integralLocalHomology (2 * m + 1) x)
    (hμ : ∀ x, Function.Bijective (fun z : ℤ => z • μ x))
    (hlocal : ∀ x : X, ∃ L : Set X, IsCompact L ∧ x ∈ interior L ∧
      ∃ b : integralRelativeHomology (2 * m + 1) Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap (2 * m + 1) (ContinuousMap.id X)
          (show Lᶜ ⊆ ({y}ᶜ : Set X) from compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) b = μ y)
    (e : C(Ioo (0 : ℝ) 1 × CircleQuotient K, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4}))
    (hcompact : IsCompact (endSet e (1 / 2))ᶜ)
    (a : IntegralH2 X)
    (ha : integralSingularCohomologyMap 2 ((singularSubspaceInclusion (endSet e (1 / 2))).comp (slice e)) a =
      hopfClass K) : False := by
  obtain ⟨w, hw⟩ := exists_relativeFundamentalClass (E := E) (2 * m + 1) hE.le μ hμ hlocal _ hcompact
  exact no_hopf_cone_end K m hm e he hclosed w hw a ha

end Link

end IndexTheory.Index.ActualLinkConeEndConsumer
#lint- only unusedArguments simpNF checkType synTaut
