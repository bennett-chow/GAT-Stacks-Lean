import IndexTheory.Geometry.CollarCylinderH4
import IndexTheory.Geometry.CollarModeColumnData
import IndexTheory.Geometry.CollarPullDirac
import IndexTheory.Hodge.CollarModeSeries
import IndexTheory.Geometry.CollarDiracSquare
import IndexTheory.Geometry.APSHalfCylinderSolutions

/-!
# The collar columns satisfy the APS conditions

The pushed collar kernel and commutator columns satisfy the mode-wise APS boundary conditions:
pairing their slices with an eigenform isolates one mode profile, whose Dirichlet or Robin
condition gives the APS condition.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section PairSlicesDeriv

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- The star identification `S : Λ^ev → Λ^odd` is an `L²` isometry. -/
theorem metricFormL2Inner_evenOddStar (u v : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    metricFormL2Inner h (evenOddStar h oY u).1 (evenOddStar h oY v).1 +
        metricFormL2Inner h (evenOddStar h oY u).2 (evenOddStar h oY v).2 =
      metricFormL2Inner h u.1 v.1 + metricFormL2Inner h u.2 v.2 := by
  obtain ⟨a, c⟩ := u
  obtain ⟨a', c'⟩ := v
  rw [evenOddStar_apply, evenOddStar_apply]
  simp only
  have h1 : metricFormL2Inner h (metricHodgeStar3Two h oY c) (metricHodgeStar3Two h oY c') =
      metricFormL2Inner h c c' := by
    rw [metricFormL2Inner_metricHodgeStar3Two]
  have h2 : metricFormL2Inner h (metricHodgeStar3Zero h oY a) (metricHodgeStar3Zero h oY a') =
      metricFormL2Inner h a a' := by
    simp only [metricFormL2Inner, metricExteriorInnerAt_metricHodgeStar3Zero]
  rw [h1, h2, add_comm]

/-- `B_odd` is `L²`-symmetric. -/
theorem oddSignatureOperator3_symmetric (X Z : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) :
    metricFormL2Inner h (oddSignatureOperator3 h oY X).1 Z.1 +
        metricFormL2Inner h (oddSignatureOperator3 h oY X).2 Z.2 =
      metricFormL2Inner h X.1 (oddSignatureOperator3 h oY Z).1 +
        metricFormL2Inner h X.2 (oddSignatureOperator3 h oY Z).2 := by
  have hX : X = evenOddStar h oY ((evenOddStar h oY).symm X) := (LinearEquiv.apply_symm_apply _ _).symm
  have hZ : Z = evenOddStar h oY ((evenOddStar h oY).symm Z) := (LinearEquiv.apply_symm_apply _ _).symm
  rw [hX, hZ, oddSignatureOperator3_evenOddStar, oddSignatureOperator3_evenOddStar,
    metricFormL2Inner_evenOddStar, metricFormL2Inner_evenOddStar]
  exact evenSignatureOperator3_symmetric h oY _ _

theorem metricFormL2Inner_neg_right' {k : ℕ} (a b : DifferentialForm (𝓡 3) Y k) :
    metricFormL2Inner h a (-b) = -metricFormL2Inner h a b := by
  rw [show -b = (-1 : ℝ) • b from (neg_one_smul ℝ b).symm, metricFormL2Inner_smul_right]
  ring

/-- **Derivative of the pairing of the slices with a `B`-eigenform.** For `φ ∈ Ω⁺` on the product
and `ξ` a `B`-eigenform with eigenvalue `λ`,
`d/ds ⟨ξ, slices_s φ⟩ = ⟨ξ, normals_s (Dφ)⟩ + λ ⟨ξ, slices_s φ⟩`. -/
theorem hasDerivAt_pair4_slices4
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h oY ξ lam)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus) (t : ℝ) :
    HasDerivAt (fun s => pair4 h ξ (slices4 s φ))
      (pair4 h ξ (normals4 t
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ)) +
        lam * pair4 h ξ (slices4 t φ)) t := by
  have hd0 : ∀ s ∈ (Set.univ : Set ℝ), ∀ y : Y, HasDerivAt
      (fun r => (slice r φ.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative φ.1)) y :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      have hu : u = ![] := funext fun i => Fin.elim0 i
      rw [hu]
      exact hasDerivAt_slice_zero φ.1 y s
  have hdk : ∀ {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)),
      ∀ s ∈ (Set.univ : Set ℝ), ∀ y : Y, HasDerivAt
      (fun r => (slice r w y : EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative w) +
        DifferentialForm.exteriorDerivative (normal w)) y :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] ℝ) s := fun w s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply w y s u
  have e0 := hasDerivAt_metricFormL2Inner_slice h ξ.1 φ.1 _ isOpen_univ hd0 (Set.mem_univ t)
  have e1 := hasDerivAt_metricFormL2Inner_slice h ξ.2.1 φ.2.1 _ isOpen_univ (hdk φ.2.1)
    (Set.mem_univ t)
  have e2 := hasDerivAt_metricFormL2Inner_slice h ξ.2.2.1 φ.2.2.1 _ isOpen_univ (hdk φ.2.2.1)
    (Set.mem_univ t)
  have e3 := hasDerivAt_metricFormL2Inner_slice h ξ.2.2.2 φ.2.2.2.1 _ isOpen_univ
    (hdk φ.2.2.2.1) (Set.mem_univ t)
  -- identification of the derivative forms through the collar equations
  have E0 : slice t (normal (DifferentialForm.exteriorDerivative φ.1)) =
      slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.1) +
        (evenSignatureOperator3 h oY (slice t φ.1, slice t φ.2.2.1)).1 := by
    ext y u
    have hu : u = ![] := funext fun i => Fin.elim0 i
    rw [hu]
    exact (hasDerivAt_slice_zero φ.1 y t).unique (collar_dirac_zero h oY hφ y t)
  have E1 : slice t (normal (DifferentialForm.exteriorDerivative φ.2.1) +
        DifferentialForm.exteriorDerivative (normal φ.2.1)) =
      slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.1) +
        (oddSignatureOperator3 h oY (slice t φ.2.1, -slice t φ.2.2.2.1)).1 := by
    ext y u
    have H := (hasDerivAt_slice_apply φ.2.1 y t u).unique (collar_dirac_one h oY hφ y t u)
    simp only [slice_add, slice_exteriorDerivative, DifferentialForm.add_apply,
      ContinuousAlternatingMap.add_apply] at H ⊢
    linarith
  have E2 : slice t (normal (DifferentialForm.exteriorDerivative φ.2.2.1) +
        DifferentialForm.exteriorDerivative (normal φ.2.2.1)) =
      slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.1) +
        (evenSignatureOperator3 h oY (slice t φ.1, slice t φ.2.2.1)).2 := by
    ext y u
    have H := (hasDerivAt_slice_apply φ.2.2.1 y t u).unique (collar_dirac_two h oY hφ y t u)
    simp only [slice_add, slice_exteriorDerivative, DifferentialForm.add_apply,
      ContinuousAlternatingMap.add_apply] at H ⊢
    linarith
  have E3 : slice t (normal (DifferentialForm.exteriorDerivative φ.2.2.2.1) +
        DifferentialForm.exteriorDerivative (normal φ.2.2.2.1)) =
      slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.2) +
        -(oddSignatureOperator3 h oY (slice t φ.2.1, -slice t φ.2.2.2.1)).2 := by
    ext y u
    have H' := collar_dirac_three h oY hφ y t u
    have hf : (fun s => (-slice s φ.2.2.2.1) y u) = fun s => -(slice s φ.2.2.2.1 y u) := by
      funext s
      rw [DifferentialForm.neg_apply]
      simp
    rw [hf] at H'
    have H := (hasDerivAt_slice_apply φ.2.2.2.1 y t u).neg.unique H'
    have hn : (-slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.2)) y u =
        -(slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.2) y u) := by
      rw [DifferentialForm.neg_apply]
      simp
    have hn2 : (-(oddSignatureOperator3 h oY (slice t φ.2.1, -slice t φ.2.2.2.1)).2) y u =
        -((oddSignatureOperator3 h oY (slice t φ.2.1, -slice t φ.2.2.2.1)).2 y u) := by
      rw [DifferentialForm.neg_apply]
      simp
    rw [hn] at H
    rw [DifferentialForm.add_apply, ContinuousAlternatingMap.add_apply, hn2]
    simp only [slice_add, slice_exteriorDerivative, DifferentialForm.add_apply,
      ContinuousAlternatingMap.add_apply] at H ⊢
    linarith
  -- eigen-symmetry
  have hev := evenSignatureOperator3_symmetric h oY (ξ.1, ξ.2.2.1) (slice t φ.1, slice t φ.2.2.1)
  rw [hξ.1] at hev
  simp only [Prod.smul_fst, Prod.smul_snd, metricFormL2Inner_smul_left] at hev
  have hodd := oddSignatureOperator3_symmetric h oY (ξ.2.1, ξ.2.2.2)
    (slice t φ.2.1, -slice t φ.2.2.2.1)
  rw [hξ.2] at hodd
  simp only [Prod.smul_fst, Prod.smul_snd, metricFormL2Inner_smul_left] at hodd
  have hfun : (fun s => pair4 h ξ (slices4 s φ)) = fun s =>
      metricFormL2Inner h ξ.1 (slice s φ.1) + metricFormL2Inner h ξ.2.1 (slice s φ.2.1) +
        metricFormL2Inner h ξ.2.2.1 (slice s φ.2.2.1) -
          metricFormL2Inner h ξ.2.2.2 (slice s φ.2.2.2.1) := by
    funext s
    simp only [pair4, slices4, metricFormL2Inner_neg_right']
    ring
  rw [hfun]
  refine (((e0.add e1).add e2).sub e3).congr_deriv ?_
  rw [E0, E1, E2, E3, metricFormL2Inner_add_right, metricFormL2Inner_add_right,
    metricFormL2Inner_add_right, metricFormL2Inner_add_right]
  simp only [pair4, slices4, normals4]
  simp only [metricFormL2Inner_neg_right'] at hodd ⊢
  linarith [hev, hodd]

end PairSlicesDeriv

end Collar

namespace Collar

section APSFromModeProfile

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- **APS conditions from a one-mode profile.** If near `s = 0` the pairing of the slices of
`φ ∈ Ω⁺` with a `B`-eigenform `ξ` (eigenvalue `λ`) is `C · F(s)` for a profile `F` with the
APS boundary behaviour of the `λ`-mode (`F(0) = 0` if `λ ≥ 0`, `F′(0) = λ F(0)` if `λ < 0`),
then `φ` satisfies the mode-wise APS conditions at `ξ`. -/
theorem aps_of_pair4_slices4_eq
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h oY ξ lam)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    {F : ℝ → ℝ} {C : ℝ}
    (hf : (fun s => pair4 h ξ (slices4 s φ)) =ᶠ[𝓝 0] fun s => C * F s)
    (hF0 : 0 ≤ lam → F 0 = 0) (hF1 : lam < 0 → HasDerivAt F (lam * F 0) 0) :
    (0 ≤ lam → pair4 h (slices4 0 φ) ξ = 0) ∧
      (lam < 0 → pair4 h ξ (normals4 0
        ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ)) = 0) := by
  have h0 : pair4 h ξ (slices4 0 φ) = C * F 0 := hf.eq_of_nhds
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · rw [pair4_comm, h0, hF0 hl, mul_zero]
  · have H := hasDerivAt_pair4_slices4 h oY hξ hφ 0
    have H2 : HasDerivAt (fun s => pair4 h ξ (slices4 s φ)) (C * (lam * F 0)) 0 :=
      ((hF1 hl).const_mul C).congr_of_eventuallyEq hf
    have := H.unique H2
    rw [h0] at this
    linarith

theorem pair4_add_right
    (ξ η η' : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) :
    pair4 h ξ (η + η') = pair4 h ξ η + pair4 h ξ η' := by
  unfold pair4
  simp only [Prod.fst_add, Prod.snd_add, metricFormL2Inner_add_right]
  ring

omit [T2Space Y] [CompactSpace Y] in
theorem slices4_add (s : ℝ)
    (A B : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) :
    slices4 s (A + B) = slices4 s A + slices4 s B := by
  unfold slices4
  simp only [Prod.fst_add, Prod.snd_add, slice_add, neg_add, Prod.mk_add_mk]

/-- Eigenforms of `B_ev` with different eigenvalues are `L²`-orthogonal. -/
theorem evenPair_eq_zero_of_eigen {u v : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2}
    {a b : ℝ} (hu : evenSignatureOperator3 h oY u = a • u)
    (hv : evenSignatureOperator3 h oY v = b • v) (hab : a ≠ b) :
    metricFormL2Inner h u.1 v.1 + metricFormL2Inner h u.2 v.2 = 0 := by
  have H := evenSignatureOperator3_symmetric h oY u v
  rw [hu, hv] at H
  simp only [Prod.smul_fst, Prod.smul_snd, metricFormL2Inner_smul_left,
    metricFormL2Inner_smul_right] at H
  have H2 : (a - b) * (metricFormL2Inner h u.1 v.1 + metricFormL2Inner h u.2 v.2) = 0 := by
    linarith
  rcases mul_eq_zero.mp H2 with H3 | H3
  · exact absurd (sub_eq_zero.mp H3) hab
  · exact H3

/-- Eigenforms of `B_odd` with different eigenvalues are `L²`-orthogonal. -/
theorem oddPair_eq_zero_of_eigen {u v : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3}
    {a b : ℝ} (hu : oddSignatureOperator3 h oY u = a • u)
    (hv : oddSignatureOperator3 h oY v = b • v) (hab : a ≠ b) :
    metricFormL2Inner h u.1 v.1 + metricFormL2Inner h u.2 v.2 = 0 := by
  have H := oddSignatureOperator3_symmetric h oY u v
  rw [hu, hv] at H
  simp only [Prod.smul_fst, Prod.smul_snd, metricFormL2Inner_smul_left,
    metricFormL2Inner_smul_right] at H
  have H2 : (a - b) * (metricFormL2Inner h u.1 v.1 + metricFormL2Inner h u.2 v.2) = 0 := by
    linarith
  rcases mul_eq_zero.mp H2 with H3 | H3
  · exact absurd (sub_eq_zero.mp H3) hab
  · exact H3

/-- A pointwise series `Σ dᵢ p(s)` with sum `f(s)` for every `s` is `(Σ dᵢ) p(s)`. -/
theorem eq_tsum_mul_of_hasSum {ι : Type*} {d : ι → ℝ} {p f : ℝ → ℝ}
    (H : ∀ s, HasSum (fun i => d i * p s) (f s)) (s : ℝ) : f s = (∑' i, d i) * p s := by
  by_cases hd : Summable d
  · exact (H s).unique (hd.hasSum.mul_right (p s))
  · by_cases hp : p s = 0
    · have H0 := H s
      simp only [hp, mul_zero] at H0 ⊢
      exact H0.unique hasSum_zero
    · exact absurd (((H s).summable.mul_right (p s)⁻¹).congr fun i =>
        mul_inv_cancel_right₀ hp (d i)) hd

/-- **The slices of a collar mode series, paired with `ξ`, as a series.** -/
theorem hasSum_pair4_slices4_modeSeriesPlus {ι : Type*} [Countable ι]
    {Ξ : ι → DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3} {w : ι → ℝ} {a : ι → ℝ → ℝ}
    (hd : ModeData h Ξ w a)
    (hb : ∀ i, metricFormL2Inner h (Ξ i).1 (Ξ i).1 ≤ 1 ∧
      metricFormL2Inner h (Ξ i).2.1 (Ξ i).2.1 ≤ 1 ∧
      metricFormL2Inner h (Ξ i).2.2.1 (Ξ i).2.2.1 ≤ 1 ∧
      metricFormL2Inner h (Ξ i).2.2.2 (Ξ i).2.2.2 ≤ 1)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) (s : ℝ) :
    HasSum (fun i => a i s * pair4 h ξ (Ξ i)) (pair4 h ξ (slices4 s (modeSeriesPlus h oY hd))) := by
  obtain ⟨b, hbs, hb'⟩ := hd.rapid 0 0 {s} isCompact_singleton (subset_univ _)
  have habs : Summable fun i => |a i s| := by
    refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_) (by simpa using hbs)
    have := hb' i s rfl
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hsm : ∀ {k : ℕ} (F : ι → DifferentialForm (𝓡 3) Y k),
      (∀ i, metricFormL2Inner h (F i) (F i) ≤ 1) →
      Summable fun i => |a i s| * (1 + metricFormL2Inner h (F i) (F i)) := by
    intro k F hF
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _)
      (by linarith [metricFormL2Inner_self_nonneg h (F i)])) (fun i => ?_) (habs.mul_left 2)
    have := hF i
    nlinarith [abs_nonneg (a i s)]
  have s0 := hasSum_metricFormL2Inner_of_hasSum h ξ.1 (fun i => (Ξ i).1) (fun i => a i s) _
    (fun y => (hasSum_slices_modeSeriesPlus h oY hd s y).1) (hsm _ fun i => (hb i).1)
  have s1 := hasSum_metricFormL2Inner_of_hasSum h ξ.2.1 (fun i => (Ξ i).2.1) (fun i => a i s) _
    (fun y => (hasSum_slices_modeSeriesPlus h oY hd s y).2.1) (hsm _ fun i => (hb i).2.1)
  have s2 := hasSum_metricFormL2Inner_of_hasSum h ξ.2.2.1 (fun i => (Ξ i).2.2.1)
    (fun i => a i s) _ (fun y => (hasSum_slices_modeSeriesPlus h oY hd s y).2.2.1)
    (hsm _ fun i => (hb i).2.2.1)
  have s3 := hasSum_metricFormL2Inner_of_hasSum h ξ.2.2.2 (fun i => (Ξ i).2.2.2)
    (fun i => a i s) _ (fun y => (hasSum_slices_modeSeriesPlus h oY hd s y).2.2.2)
    (hsm _ fun i => (hb i).2.2.2)
  convert ((s0.add s1).add s2).add s3 using 1
  all_goals first
    | rfl
    | (funext i
       simp only [pair4]
       ring)

/-- Bounds on the `L²` norms of the components of the even and odd mode tuples of the basis. -/
theorem evenSigForm_modeTuple_le (i : evenSigIdx h oY) :
    (metricFormL2Inner h (evenModeTuple (evenSigForm h oY i)).1
        (evenModeTuple (evenSigForm h oY i)).1 ≤ 1 ∧
      metricFormL2Inner h (evenModeTuple (evenSigForm h oY i)).2.1
        (evenModeTuple (evenSigForm h oY i)).2.1 ≤ 1 ∧
      metricFormL2Inner h (evenModeTuple (evenSigForm h oY i)).2.2.1
        (evenModeTuple (evenSigForm h oY i)).2.2.1 ≤ 1 ∧
      metricFormL2Inner h (evenModeTuple (evenSigForm h oY i)).2.2.2
        (evenModeTuple (evenSigForm h oY i)).2.2.2 ≤ 1) ∧
    (metricFormL2Inner h (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).1
        (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).1 ≤ 1 ∧
      metricFormL2Inner h (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).2.1
        (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).2.1 ≤ 1 ∧
      metricFormL2Inner h (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).2.2.1
        (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).2.2.1 ≤ 1 ∧
      metricFormL2Inner h (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).2.2.2
        (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).2.2.2 ≤ 1) := by
  have hn : metricFormL2Inner h (evenSigForm h oY i).1 (evenSigForm h oY i).1 +
      metricFormL2Inner h (evenSigForm h oY i).2 (evenSigForm h oY i).2 = 1 := by
    rw [← inner_evenFormToL2, (evenSigEigenvalue_spec h oY).1 i, real_inner_self_eq_norm_sq,
      (evenSigBasis h oY).orthonormal.1 i, one_pow]
  have ho := metricFormL2Inner_evenOddStar h oY (evenSigForm h oY i) (evenSigForm h oY i)
  have p1 := metricFormL2Inner_self_nonneg h (evenSigForm h oY i).1
  have p2 := metricFormL2Inner_self_nonneg h (evenSigForm h oY i).2
  have q1 := metricFormL2Inner_self_nonneg h (evenOddStar h oY (evenSigForm h oY i)).1
  have q2 := metricFormL2Inner_self_nonneg h (evenOddStar h oY (evenSigForm h oY i)).2
  simp only [evenModeTuple, oddModeTuple, metricFormL2Inner_zero_left]
  refine ⟨⟨by linarith, by norm_num, by linarith, by norm_num⟩,
    ⟨by norm_num, by linarith, by norm_num, by linarith⟩⟩

/-- **The pairing of the slices of a two-sided column with a `B`-eigenform is one profile.**
If the even and odd coefficients are `cᵢ P(λᵢ, s)` and `dᵢ P(λᵢ, s)` for one profile family
`P(λ, ·)`, then for an eigenform `ξ` with eigenvalue `λ`, `⟨ξ, slices_s W⟩ = C · P(λ, s)`. -/
theorem exists_pair4_slices4_column_eq {P : ℝ → ℝ → ℝ} {cE cO : evenSigIdx h oY → ℝ}
    (hdE : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => cE i * P (evenSigEigenvalue h oY i) s))
    (hdO : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s => cO i * P (evenSigEigenvalue h oY i) s))
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h oY ξ lam) :
    ∃ C : ℝ, ∀ s, pair4 h ξ (slices4 s (modeSeriesPlus h oY hdE + modeSeriesPlus h oY hdO)) =
      C * P lam s := by
  classical
  have : Countable (evenSigIdx h oY) := countable_evenSigIdx h oY
  set lamI := evenSigEigenvalue h oY
  let dE : evenSigIdx h oY → ℝ := fun i =>
    if lamI i = lam then cE i * pair4 h ξ (evenModeTuple (evenSigForm h oY i)) else 0
  let dO : evenSigIdx h oY → ℝ := fun i =>
    if lamI i = lam then cO i * pair4 h ξ (oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
    else 0
  have hE : ∀ s, HasSum (fun i => dE i * P lam s)
      (pair4 h ξ (slices4 s (modeSeriesPlus h oY hdE))) := by
    intro s
    convert hasSum_pair4_slices4_modeSeriesPlus h oY hdE
      (fun i => (evenSigForm_modeTuple_le h oY i).1) ξ s using 1
    funext i
    simp only [dE]
    split_ifs with hi
    · rw [hi]
      ring
    · have h0 : pair4 h ξ (evenModeTuple (evenSigForm h oY i)) = 0 := by
        have := evenPair_eq_zero_of_eigen h oY (u := (ξ.1, ξ.2.2.1)) hξ.1
          ((evenSigEigenvalue_spec h oY).2.1 i) (Ne.symm hi)
        simp only [pair4, evenModeTuple, metricFormL2Inner_zero_right]
        linarith
      rw [h0]
      ring
  have hO : ∀ s, HasSum (fun i => dO i * P lam s)
      (pair4 h ξ (slices4 s (modeSeriesPlus h oY hdO))) := by
    intro s
    convert hasSum_pair4_slices4_modeSeriesPlus h oY hdO
      (fun i => (evenSigForm_modeTuple_le h oY i).2) ξ s using 1
    funext i
    simp only [dO]
    split_ifs with hi
    · rw [hi]
      ring
    · have h0 : pair4 h ξ (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) = 0 := by
        have := oddPair_eq_zero_of_eigen h oY (u := (ξ.2.1, ξ.2.2.2)) hξ.2
          ((oddSignatureOperator3_eigen_iff h oY _ _).mpr ((evenSigEigenvalue_spec h oY).2.1 i))
          (Ne.symm hi)
        simp only [pair4, oddModeTuple, metricFormL2Inner_zero_right]
        linarith
      rw [h0]
      ring
  refine ⟨(∑' i, dE i) + ∑' i, dO i, fun s => ?_⟩
  rw [slices4_add, pair4_add_right, eq_tsum_mul_of_hasSum hE s, eq_tsum_mul_of_hasSum hO s]
  ring

end APSFromModeProfile

end Collar

namespace Collar

section ColumnAPS

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

omit [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM] in
/-- Where `χ = 1`, the cut-off pullback of a pushed neck-supported tuple is the tuple. -/
theorem collarPull_neckPush_apply {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    (hw : NeckSupported c w) {p : Y × ℝ} (hp : p ∈ c.source) (hχp : χ p = 1) :
    collarPull c χ hχ (neckPush c w) p = w p := by
  rw [collarPull_apply_of_mem c χ hχ _ hp, hχp, one_smul, neckPush_comp_mfderiv hw hp]

/-- **Mode-wise APS conditions for a pushed two-sided column.** Let `W` be the sum of an even and
an odd collar mode series whose coefficients are `cᵢ P(λᵢ, s)`, `dᵢ P(λᵢ, s)` for a profile family
`P` with the APS boundary behaviour of each mode, and vanish off `[-R/2, ε]`. Then the pushed tuple
`push W` satisfies the mode-wise APS conditions of the H4 test class (through `χ c^*`, with `χ = 1`
on an open `U ⊇ Y × (-R, 0]`). -/
theorem aps_neckPushT_column (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1)
    {R ε : ℝ} (hR : 0 < R) (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {P : ℝ → ℝ → ℝ} (hP0 : ∀ lam, 0 ≤ lam → P lam 0 = 0)
    (hP1 : ∀ lam, lam < 0 → HasDerivAt (P lam) (lam * P lam 0) 0)
    (hPs : ∀ lam s, s < -R / 2 ∨ ε < s → P lam s = 0) {cE cO : evenSigIdx h oY → ℝ}
    (hdE : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => cE i * P (evenSigEigenvalue h oY i) s))
    (hdO : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s => cO i * P (evenSigEigenvalue h oY i) s))
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) (lam : ℝ) (hξ : IsBEigen h oY ξ lam) :
    (0 ≤ lam → pair4 h (slices4 0 (collarPullT c χ hχ
        (neckPushT c (modeSeriesPlus h oY hdE + modeSeriesPlus h oY hdO)))) ξ = 0) ∧
      (lam < 0 → pair4 h ξ (normals4 0
        ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
          (collarPullT c χ hχ
            (neckPushT c (modeSeriesPlus h oY hdE + modeSeriesPlus h oY hdO))))) = 0) := by
  set W := modeSeriesPlus h oY hdE + modeSeriesPlus h oY hdO with hWdef
  have hWp : W ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus :=
    add_mem (modeSeriesPlus_mem_plus h oY hdE) (modeSeriesPlus_mem_plus h oY hdO)
  have hWs : TupleNeckSupportedIn c V W :=
    TupleNeckSupportedIn.add c (tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV hdE
        fun i s hs => by simp only [hPs _ s hs, mul_zero])
      (tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV hdO fun i s hs => by
        simp only [hPs _ s hs, mul_zero])
  have hGp := collarPullT_mem_plus (hχ := hχ) hc hχV (neckPushT_mem_plus hc hWs hWp)
  -- a tube around `Y × {0}` inside `U`
  obtain ⟨U0, V0, -, hV0, hU0, h0V0, hsub⟩ := generalized_tube_lemma (isCompact_univ (X := Y))
    (isCompact_singleton (x := (0 : ℝ))) hU (fun p hp => hAU ⟨mem_univ _,
      by rw [hp.2]; exact ⟨by linarith, le_rfl⟩⟩)
  have hslice : ∀ s ∈ V0, slices4 s (collarPullT c χ hχ (neckPushT c W)) = slices4 s W := by
    intro s hs
    have hpt : ∀ y : Y, ((y, s) : Y × ℝ) ∈ U := fun y => hsub ⟨hU0 (mem_univ y), hs⟩
    have e : ∀ {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k),
        NeckSupported c w → slice s (collarPull c χ hχ (neckPush c w)) = slice s w := by
      intro k w hw
      ext y u
      rw [slice_apply_apply, slice_apply_apply,
        collarPull_neckPush_apply hw (hUS (hpt y)) (hχU _ (hpt y))]
    simp only [slices4, collarPullT, neckPushT, e _ hWs.1.neckSupported,
      e _ hWs.2.1.neckSupported, e _ hWs.2.2.1.neckSupported, e _ hWs.2.2.2.1.neckSupported]
  obtain ⟨C, hC⟩ := exists_pair4_slices4_column_eq h oY hdE hdO hξ
  have hf : (fun s => pair4 h ξ (slices4 s (collarPullT c χ hχ (neckPushT c W)))) =ᶠ[𝓝 0]
      fun s => C * P lam s := by
    filter_upwards [hV0.mem_nhds (h0V0 rfl)] with s hs
    rw [hslice s hs, hC s]
  exact aps_of_pair4_slices4_eq h oY hξ hGp hf (hP0 lam) (hP1 lam)

end ColumnAPS

end Collar

namespace Collar

section ColumnAPSInstances

open SpectralEta ModeSeries

/-- The cut-off mode profile has the APS boundary behaviour of its mode. -/
theorem modeProfile_aps {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    {t : ℝ} (ht : 0 < t) (v : ℝ) :
    (∀ lam, 0 ≤ lam → modeProfile ψ lam v t 0 = 0) ∧
      ∀ lam, lam < 0 → HasDerivAt (modeProfile ψ lam v t) (lam * modeProfile ψ lam v t 0) 0 := by
  refine ⟨fun lam hl => ?_, fun lam hl => ?_⟩
  · rw [(modeProfile_boundary hψ hψ1 lam v t).1]
    exact (apsHeatKernel_boundary lam ht v).1 hl
  · have hd : HasDerivAt (modeProfile ψ lam v t) (deriv (modeProfile ψ lam v t) 0) 0 :=
      ((contDiff_modeProfile hψ lam v t).differentiable (by simp)).differentiableAt.hasDerivAt
    obtain ⟨hF0, hF1⟩ := modeProfile_boundary hψ hψ1 lam v t
    have hk := (apsHeatKernel_boundary lam ht v).2 hl
    convert hd using 1
    rw [hF1, hk.deriv, hF0]
    ring

/-- The cut-off commutator profile vanishes near the boundary. -/
theorem modeCommutator_eventuallyEq_zero {ψ : ℝ → ℝ} (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    (lam v t : ℝ) : modeCommutator ψ lam v t =ᶠ[𝓝 0] fun _ => 0 := by
  have e1 : ψ =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := hψ1
  have d1 : deriv ψ =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [e1.deriv] with u hu
    rw [hu, deriv_const]
  have d2 : deriv (deriv ψ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [d1.deriv] with u hu
    rw [hu, deriv_const]
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto (0 : ℝ)
  filter_upwards [hneg.eventually d1, hneg.eventually d2] with s h1 h2
  unfold modeCommutator
  rw [h1, h2]
  ring

/-- The cut-off commutator profile has (trivially) the APS boundary behaviour. -/
theorem modeCommutator_aps {ψ : ℝ → ℝ} (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) (t v : ℝ) :
    (∀ lam, 0 ≤ lam → modeCommutator ψ lam v t 0 = 0) ∧
      ∀ lam, lam < 0 →
        HasDerivAt (modeCommutator ψ lam v t) (lam * modeCommutator ψ lam v t 0) 0 := by
  refine ⟨fun lam _ => (modeCommutator_eventuallyEq_zero hψ1 lam v t).eq_of_nhds, fun lam _ => ?_⟩
  have he := modeCommutator_eventuallyEq_zero hψ1 lam v t
  rw [he.eq_of_nhds, mul_zero]
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

/-- **(C3) The cylinder column is an APS test**: the pushed column `push W_t` (whose Whitney
value is `Ψ K̃_t(·, x′) b`, `formVec4_cylColumn`) satisfies the mode-wise APS conditions of the
H4 test class, for every eigenform of `B`. -/
theorem aps_cylColumn (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1)
    {R ε : ℝ} (hR : 0 < R) (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n) (e' : Whitney.Data.OddFibre WY.n) :
    ∀ ξ lam, IsBEigen h oY ξ lam →
      (0 ≤ lam → pair4 h (slices4 0 (collarPullT c χ hχ
        (neckPushT c (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ ht u' y' e) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ ht u' y' e'))))) ξ = 0) ∧
      (lam < 0 → pair4 h ξ (normals4 0
        ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
          (collarPullT c χ hχ
            (neckPushT c (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ ht u' y' e) +
              modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ ht u' y' e')))))) = 0) :=
  fun ξ lam hξ => aps_neckPushT_column hc hχV hU hUS hχU hR hAU hwS hwV
    (P := fun lam s => modeProfile ψ lam u' t s) (modeProfile_aps hψ hψ1 ht u').1
    (modeProfile_aps hψ hψ1 ht u').2
    (fun lam _s hs => modeProfile_eq_zero_off hψ0 hψε lam u' t hs)
    (modeData_cylEven WY h oY hψ ht u' y' e) (modeData_cylOdd WY h oY hψ ht u' y' e') ξ lam hξ

/-- **(C3) for the commutator column** (the `R`-columns): it vanishes near `s = 0`. -/
theorem aps_cylCommColumn (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1)
    {R ε : ℝ} (hR : 0 < R) (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n) (e' : Whitney.Data.OddFibre WY.n) :
    ∀ ξ lam, IsBEigen h oY ξ lam →
      (0 ≤ lam → pair4 h (slices4 0 (collarPullT c χ hχ
        (neckPushT c (modeSeriesPlus h oY (modeData_commEven WY h oY hψ ht u' y' e) +
          modeSeriesPlus h oY (modeData_commOdd WY h oY hψ ht u' y' e'))))) ξ = 0) ∧
      (lam < 0 → pair4 h ξ (normals4 0
        ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
          (collarPullT c χ hχ
            (neckPushT c (modeSeriesPlus h oY (modeData_commEven WY h oY hψ ht u' y' e) +
              modeSeriesPlus h oY (modeData_commOdd WY h oY hψ ht u' y' e')))))) = 0) :=
  fun ξ lam hξ => aps_neckPushT_column hc hχV hU hUS hχU hR hAU hwS hwV
    (P := fun lam s => modeCommutator ψ lam u' t s) (modeCommutator_aps hψ1 t u').1
    (modeCommutator_aps hψ1 t u').2
    (fun lam _s hs => modeCommutator_eq_zero_off hψ0 hψε lam u' t hs)
    (modeData_commEven WY h oY hψ ht u' y' e) (modeData_commOdd WY h oY hψ ht u' y' e') ξ lam hξ

end ColumnAPSInstances

end Collar

end IndexTheory
