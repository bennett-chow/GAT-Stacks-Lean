/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingChartpiece

/-! # A finite regular cover from the affine pivots of the fiber -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- Affine algebraic loci, inverse germs and a single tuple of coordinates
on each chart. The pivot ratios use the given projective lift. -/
def nativeDiscFiberPivots {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (Z : Set Y) (V : Y → EuclideanSpace ℂ (Fin n))
    (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F) : Prop :=
  ∃ (A : Fin n → Set Y) (X : Fin n → Set (Fin n → ℂ)) (u : Fin n → Y → Fin n → ℂ),
    Z = ⋃ i, A i ∧
    (∀ i, X i = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (X i))) ∧
    (∀ i, MapsTo (u i) (A i) (X i) ∧ ContinuousOn (u i) (A i) ∧ Set.InjOn (u i) (A i)) ∧
    (∀ i, ∀ x ∈ A i, ∃ r : (Fin n → ℂ) → F,
      r (u i x) = c x x ∧ (∀ᶠ y in 𝓝[A i] x, r (u i y) = c x y) ∧
      ContDiffAt ℂ 2 r (u i x) ∧
      ∀ᶠ z in 𝓝[X i] (u i x), (c x).symm (r z) ∈ A i ∧ u i ((c x).symm (r z)) = z) ∧
    ∀ x, ∃ (w : F → Fin n → ℂ) (o : Fin n),
      Function.Injective (fderiv ℂ w (c x x)) ∧
      (∃ a : ℂ, a ≠ 0 ∧ ∀ j, V x j = a * w (c x x) j) ∧
      ∀ z ∈ U x, ContDiffAt ℂ ∞ w z ∧ w z o = 1 ∧
        ∀ i, ((c x).symm z ∈ A i ↔ (c x).symm z ∈ Z ∧ w z i ≠ 0) ∧
          ((c x).symm z ∈ A i → u i ((c x).symm z) = fun j => w z j / w z i)

/-- Obtain the finite cover of the actual subtype, including isolated
points, homogeneous boundary equations and measured graph partitions. -/
def nativeDiscMarkingPivotcoverContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    {n : ℕ} (Z : Set Y) (V : Y → EuclideanSpace ℂ (Fin n))
    (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F),
    (∀ y, c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y) →
    (∀ y, y ∈ (c y).source ∧ IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y) →
    nativeDiscFiberPivots Z V c U →
    ∃ (l : ℕ) (S : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S i)) ∧
      ∀ i, (∃ x, S i = {x}) ∨ ∃ d : ℕ, nativeDiscChartPiece (S i) Subtype.val V c U d

open MvPolynomial
open private polynomial_smooth affine_minors from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal
open private minor_onto from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceBorder

section Pivots

variable {n : ℕ}

private lemma pivot_form (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    ∃ (d : ℕ) (Q : EuclideanSpace ℂ (Fin n) → ℂ), ContDiff ℂ ∞ Q ∧
      (∀ (r : ℂ) z, Q (r • z) = r ^ d * Q z) ∧
      ∀ z, z i ≠ 0 → Q z = z i ^ d * eval (fun j => z j / z i) p := by
  have hc (j : Fin n) : ContDiff ℂ ∞ (fun z : EuclideanSpace ℂ (Fin n) => z j) :=
    (EuclideanSpace.proj (𝕜 := ℂ) j).contDiff
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => a, contDiff_const, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨d, P, hP, hp, h₁⟩ := hp
    obtain ⟨e, Q, hQ, hq, h₂⟩ := hq
    refine ⟨d + e, fun z => P z * z i ^ e + Q z * z i ^ d,
      (hP.mul ((hc i).pow e)).add (hQ.mul ((hc i).pow d)), ?_, ?_⟩
    · intro r z
      dsimp only
      rw [hp, hq, PiLp.smul_apply, smul_eq_mul, pow_add, mul_pow, mul_pow]
      ring
    intro z hz
    dsimp only
    rw [h₁ z hz, h₂ z hz, map_add, pow_add]
    ring
  | mul_X p j hp =>
    obtain ⟨d, P, hP, hp, h₁⟩ := hp
    refine ⟨d + 1, fun z => P z * z j, hP.mul (hc j), ?_, ?_⟩
    · intro r z
      dsimp only
      rw [hp, PiLp.smul_apply, smul_eq_mul, pow_succ]
      ring
    intro z hz
    dsimp only
    rw [h₁ z hz, map_mul, eval_X, pow_succ]
    field_simp

variable {Y : Type*} [TopologicalSpace Y]

private lemma pivot_boundary (Z A : Set Y) (V : Y → EuclideanSpace ℂ (Fin n))
    (i : Fin n) (u : Y → Fin n → ℂ) (W : Set (Fin n → ℂ)) (p : MvPolynomial (Fin n) ℂ)
    (ha : ∀ x, (x ∈ A ↔ x ∈ Z ∧ V x i ≠ 0) ∧
      (x ∈ A → u x = fun j => V x j / V x i))
    (hu : ContinuousOn u A) (he : W = zeroLocus ℂ (vanishingIdeal ℂ W)) :
    let S := {x ∈ A | u x ∈ W ∧ eval (u x) p ≠ 0}
    let R := (Subtype.val : Z → Y) ⁻¹' S
    ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin n) → ℂ), ContDiff ℂ ∞ P ∧
      (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
      ∀ x ∈ closure R, x ∈ R ↔ P (V x.val) ≠ 0 := by
  intro S R
  obtain ⟨d, Q, hQ, hq, hv⟩ := pivot_form i p
  refine ⟨d + 1, fun z => Q z * z i, hQ.mul
    (EuclideanSpace.proj (𝕜 := ℂ) i).contDiff, ?_, ?_⟩
  · intro r z
    dsimp only
    rw [hq, PiLp.smul_apply, smul_eq_mul, pow_succ]
    ring
  intro x hx
  by_cases hn : V x.val i = 0
  · exact iff_of_false (fun h => ((ha x.val).1.mp h.1).2 hn) (by simp [hn])
  have hA := (ha x.val).1.mpr ⟨x.property, hn⟩
  have hS : x.val ∈ closure S :=
    continuous_subtype_val.continuousWithinAt.mem_closure hx (fun _ h => h)
  have hw : u x.val ∈ W := by
    rw [he]
    intro f hf
    have hcl : IsClosed {z | eval z f = (0 : ℂ)} :=
      isClosed_eq (polynomial_smooth f).continuous continuous_const
    exact hcl.closure_subset (((hu x.val hA).mono (show S ⊆ A from fun _ h => h.1)).mem_closure
      hS (fun _ h => mem_vanishingIdeal_iff.mp hf _ h.2.1))
  dsimp only
  rw [hv _ hn, ← (ha x.val).2 hA]
  exact ⟨fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) h.2.2) hn,
    fun h => ⟨hA, hw, fun e => h (by rw [e, mul_zero, zero_mul])⟩⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private lemma pivot_partition {m k : ℕ} (A : Set Y) (u : Y → Fin n → ℂ)
    (W : Set (Fin n → ℂ)) (P : Fin m → MvPolynomial (Fin n) ℂ) (s : Fin k → Fin m)
    (t : Fin k → Fin n) (i : Fin n) (a : OpenPartialHomeomorph Y F) (U : Set F)
    (x : F) (w : F → Fin n → ℂ) (o : Fin n) (hk : k < n)
    (hinj : Set.InjOn u A) (hspan : Ideal.span (Set.range P) = vanishingIdeal ℂ W)
    (hu : IsOpen U) (ht : U ⊆ a.target) (hx : x ∈ U)
    (hw : Function.Injective (fderiv ℂ w x))
    (hd : ∀ z ∈ U, ContDiffAt ℂ ∞ w z ∧ w z o = 1 ∧
      (a.symm z ∈ A → w z i ≠ 0 ∧ u (a.symm z) = fun j => w z j / w z i)) :
    let J := Matrix.of fun b r => pderiv r (P b)
    let S := {y ∈ A | u y ∈ W ∧ eval (u y) (J.submatrix s t).det ≠ 0}
    let R := U ∩ a.symm ⁻¹' S
    (∀ z ∈ R, nativeDiscMarkingPatch R z (n - k)) →
    nativeDiscMarkingPartition R U x := by
  intro J S R hpatch
  apply native_disc_marking_partition
  apply native_disc_marking_cover
  apply native_disc_marking_sheets
  apply native_disc_marking_projection
  obtain ⟨N, hN⟩ := native_disc_marking_slice (fun j => P (s j)) hk.le
  refine ⟨inter_subset_left, hu, hx, n, n - k, w, N, Nat.sub_pos_of_lt hk, hpatch,
    (hd x hx).1, hw, hN R w o i ?_ ?_⟩
  · intro y hy z hz he
    apply a.symm.injOn (ht hy.1) (ht hz.1)
    apply hinj hy.2.1 hz.2.1
    rw [((hd y hy.1).2.2 hy.2.1).2, ((hd z hz.1).2.2 hz.2.1).2]
    exact he
  intro z hz
  have hmem : a.symm z ∈ S := hz.2
  obtain ⟨h₁, h₂, h₃⟩ := hd z hz.1
  obtain ⟨h₄, h₅⟩ := h₃ hmem.1
  refine ⟨h₁.differentiableAt (by simp), h₂, h₄, ?_, ?_⟩
  · dsimp only
    rw [← h₅]
    funext j
    have h : P (s j) ∈ vanishingIdeal ℂ W := by
      rw [← hspan]
      exact Ideal.subset_span (Set.mem_range_self _)
    exact mem_vanishingIdeal_iff.mp h _ hmem.2.1
  dsimp only
  rw [← h₅]
  let y := u (a.symm z)
  let D := fun z j => eval z (P (s j))
  let Q := fun z j => eval z (P j)
  have hQ : ContDiff ℂ 2 Q := contDiff_pi.mpr fun j => polynomial_smooth (P j)
  have hf : ContDiffAt ℂ 2 D y := contDiffAt_pi.mpr fun j =>
    (polynomial_smooth (P (s j))).contDiffAt
  intro b
  obtain ⟨v, hv⟩ := minor_onto (fderiv ℂ Q y) s t ((affine_minors P y s t).trans_ne hmem.2.2) b
  refine ⟨v, ?_⟩
  funext j
  exact (DFunLike.congr_fun (fderiv_apply (hf.differentiableAt (by decide)) j) v).symm.trans
    ((DFunLike.congr_fun (fderiv_apply (hQ.differentiable (by decide) y) (s j)) v).trans
      (congrFun hv j))

variable [ChartedSpace F Y]

omit [FiniteDimensional ℂ F] in
private lemma pivot_patch {d : ℕ} (A : Set Y) (u : Y → Fin n → ℂ)
    (X R : Set (Fin n → ℂ)) (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F)
    (hc : ∀ y, c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y)
    (hu : ∀ y, y ∈ (c y).source ∧ IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y)
    (hr : ∀ x ∈ A, ∃ r : (Fin n → ℂ) → F,
      r (u x) = c x x ∧ (∀ᶠ y in 𝓝[A] x, r (u y) = c x y) ∧ ContDiffAt ℂ 2 r (u x) ∧
      ∀ᶠ z in 𝓝[X] (u x), (c x).symm (r z) ∈ A ∧ u ((c x).symm (r z)) = z)
    (hsub : R ⊆ X) (hpa : ∀ b ∈ R, nativeDiscMarkingPatch R b d)
    (x : Y) (i : Fin n) (w : F → Fin n → ℂ)
    (hd : ∀ z ∈ U x, ContDiffAt ℂ ∞ w z ∧
      ((c x).symm z ∈ A → w z i ≠ 0 ∧ u ((c x).symm z) = fun j => w z j / w z i)) :
    let B := U x ∩ (c x).symm ⁻¹' {y ∈ A | u y ∈ R}
    ∀ z ∈ B, nativeDiscMarkingPatch B z d := by
  intro B z hz
  let y := (c x).symm z
  have hy : y ∈ A ∧ u y ∈ R := hz.2
  have hz' := (hu x).2.2.1 hz.1
  have hy' : y ∈ (c x).source := (c x).map_target hz'
  have hz₀ : c x y = z := (c x).right_inv hz'
  have h₀ := (hu y).1
  obtain ⟨r, hr₀, hrl, hrd, hrr⟩ := hr y hy.1
  let f := fun b j => w b j / w b i
  have hf := contDiffAt_pi.mp (hd z hz.1).1
  have hfd : ContDiffAt ℂ 2 f z := contDiffAt_pi.mpr fun j =>
    ((hf j).div (hf i) ((hd z hz.1).2 hy.1).1).of_le (by simp)
  have htr : ContDiffAt ℂ ∞ (⇑(c x) ∘ (c y).symm) (c y y) :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas (hc x)
      (by rwa [(c y).left_inv h₀])).comp _ (contMDiffAt_symm_of_mem_maximalAtlas
        (hc y) ((c y).map_source h₀)))
  rw [← hz₀]
  refine native_disc_marking_patch A R u y (c y) (c x) (U x) r f hy.1 hy.2
    h₀ hy' ?_ (htr.of_le (by simp)) hr₀ hrd hrl ?_ ?_ ?_ (hpa _ hy.2)
  · rw [hz₀]
    exact (hu x).2.1.mem_nhds hz.1
  · exact hrr.filter_mono (nhdsWithin_mono _ hsub)
  · rwa [hz₀]
  rw [hz₀]
  filter_upwards [(hu x).2.1.mem_nhds hz.1] with b hb h
  exact ((hd b hb).2 h).2.symm

end Pivots

private def coveredByPieces {B : Type*} (P : Set B → Prop) (S : Set B) : Prop :=
  ∃ t : Set (Set B), t.Finite ∧ (∀ R ∈ t, P R) ∧ ∀ x ∈ S, ∃ R ∈ t, x ∈ R

private lemma pieces_union {B : Type*} {l : ℕ} (P : Set B → Prop) (S : Set B)
    (A : Fin l → Set B) (ha : ∀ x ∈ S, ∃ i, x ∈ A i)
    (hp : ∀ i, coveredByPieces P (A i)) : coveredByPieces P S := by
  unfold coveredByPieces at hp
  choose t ht hg hc using hp
  refine ⟨⋃ i, t i, finite_iUnion ht, ?_, ?_⟩
  · intro R hR
    obtain ⟨i, hi⟩ := mem_iUnion.mp hR
    exact hg i R hi
  intro x hx
  obtain ⟨i, hi⟩ := ha x hx
  obtain ⟨R, hR, hr⟩ := hc i x hi
  exact ⟨R, mem_iUnion.mpr ⟨i, hR⟩, hr⟩

/-- Stratify the affine loci, lift their principal opens, and separate
the zero-dimensional case before applying the graph bounds. -/
theorem native_disc_marking_pivotcover : nativeDiscMarkingPivotcoverContract := by
  classical
  intro F _ _ _ Y _ _ _ n Z V c U hc hu hdata
  obtain ⟨A, X, u, hA, hX, hmaps, hr, hw⟩ := hdata
  have ha (i : Fin n) (x : Y) : (x ∈ A i ↔ x ∈ Z ∧ V x i ≠ 0) ∧
      (x ∈ A i → u i x = fun j => V x j / V x i) := by
    obtain ⟨w, o, _, ⟨a, hn, he⟩, hd⟩ := hw x
    have hi := (hd (c x x) (hu x).2.2.2).2.2 i
    rw [(c x).left_inv (hu x).1] at hi
    refine ⟨?_, ?_⟩
    · simpa only [he i, mul_ne_zero_iff, hn, ne_eq, not_false_eq_true, true_and] using hi.1
    intro hx
    rw [hi.2 hx]
    funext j
    rw [he j, he i, mul_div_mul_left _ _ hn]
  let Good := fun S : Set Z =>
    (∃ x, S = {x}) ∨ ∃ d : ℕ, nativeDiscChartPiece S Subtype.val V c U d
  suffices hs : coveredByPieces Good univ by
    obtain ⟨t, ht, hg, hcov⟩ := hs
    let := ht.fintype
    let e := (Fintype.equivFin t).symm
    refine ⟨_, fun i => (e i).val, ?_, fun i => hg _ (e i).property⟩
    intro x
    obtain ⟨R, hR, hx⟩ := hcov x (mem_univ _)
    obtain ⟨i, hi⟩ := e.surjective ⟨R, hR⟩
    refine ⟨i, subset_closure ?_⟩
    dsimp only
    rw [hi]
    exact hx
  refine pieces_union Good univ (fun i => Subtype.val ⁻¹' A i) ?_ ?_
  · intro x _
    have hx : x.val ∈ ⋃ i, A i := hA ▸ x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, hi⟩
  intro i
  obtain ⟨l, W, p, hcover, hprin⟩ := native_disc_piece_strata (X i) (hX i)
  let B := fun j => {y ∈ A i | u i y ∈ W j ∧ eval (u i y) (p j) ≠ 0}
  refine pieces_union Good _ (fun j => Subtype.val ⁻¹' B j) ?_ ?_
  · intro x hx
    have hm := (hmaps i).1 hx
    rw [hcover] at hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    exact ⟨j, hx, hj⟩
  intro j
  obtain ⟨hsub, ⟨k, m, P, s, t, he, hspan, hdet, _, hv⟩, _⟩ := hprin j
  let J := Matrix.of fun a r => pderiv r (P a)
  let R := {z ∈ W j | eval z (J.submatrix s t).det ≠ 0}
  let S := {y ∈ A i | u i y ∈ R}
  let D := (Subtype.val : Z → Y) ⁻¹' S
  have hB : B j = S := by
    unfold B
    rw [hdet]
    rfl
  rw [hB]
  change coveredByPieces Good D
  rcases le_or_gt n k with hk | hk
  · have hzero (x) (hx : x ∈ W j) (a) : eval x (P a) = 0 := by
      have h : P a ∈ vanishingIdeal ℂ (W j) := by
        rw [← hspan]
        exact Ideal.subset_span (Set.mem_range_self _)
      exact mem_vanishingIdeal_iff.mp h _ hx
    have hf : R.Finite := native_disc_marking_finite (W j) P s t hk hzero
    have hs : S.Finite := hf.of_injOn (fun _ hy => hy.2) ((hmaps i).2.2.mono fun _ h => h.1)
    have hd : D.Finite := hs.of_injOn (f := Subtype.val) (fun _ h => h)
      Subtype.val_injective.injOn
    refine ⟨(fun x => {x}) '' D, hd.image _, ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact Or.inl ⟨x, rfl⟩
    exact fun x hx => ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩
  have him : Subtype.val '' D = S := by
    refine Set.Subset.antisymm (image_subset_iff.mpr (fun _ h => h)) ?_
    exact fun x hx => ⟨⟨x, ((ha i x).1.mp hx.1).1⟩, hx, rfl⟩
  have hlocal (x : Y) : let C := U x ∩ (c x).symm ⁻¹' S
      (∀ z ∈ C, nativeDiscMarkingPatch C z (n - k)) ∧
        nativeDiscMarkingPartition C (U x) (c x x) := by
    intro C
    obtain ⟨w, o, hinj, _, hd⟩ := hw x
    have hh (z) (hz : z ∈ U x) (h : (c x).symm z ∈ A i) :=
      And.intro (((hd z hz).2.2 i).1.mp h).2 (((hd z hz).2.2 i).2 h)
    have hp : ∀ z ∈ C, nativeDiscMarkingPatch C z (n - k) :=
      pivot_patch (A i) (u i) (X i) R c U hc hu (hr i) (fun _ h => hsub h.1)
        (native_disc_marking_regular (W j) P s t he hspan hv) x i w
        (fun z hz => ⟨(hd z hz).1, hh z hz⟩)
    exact ⟨hp, pivot_partition (A i) (u i) (W j) P s t i (c x) (U x) (c x x) w o hk
      (hmaps i).2.2 hspan (hu x).2.1 (hu x).2.2.1 (hu x).2.2.2 hinj
      (fun z hz => ⟨(hd z hz).1, (hd z hz).2.1, hh z hz⟩) hp⟩
  refine ⟨{D}, finite_singleton _, ?_, fun x hx => ⟨D, rfl, hx⟩⟩
  rintro _ rfl
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hk).ne'
  refine Or.inr ⟨d, pivot_boundary Z (A i) V i (u i) (W j) (J.submatrix s t).det
    (ha i) (hmaps i).2.1 he, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [him, ← Nat.succ_eq_add_one, ← hd]
    exact (hlocal x.val).1 _ ⟨(hu x.val).2.2.2, by
      rw [mem_preimage, (c x.val).left_inv (hu x.val).1]
      exact hx⟩
  intro x _ _
  dsimp only
  rw [him]
  exact (hlocal x.val).2

end DifferentialGeometry.PDE.RicciFlow
end
