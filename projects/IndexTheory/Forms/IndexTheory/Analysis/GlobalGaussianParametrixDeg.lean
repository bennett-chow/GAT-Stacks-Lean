import IndexTheory.Analysis.LocalGaussianColumnP2P4Deg
import IndexTheory.Geometry.WhitneyFormMetricBound
import IndexTheory.Analysis.BundleGaussianPolynomial
import IndexTheory.Connection.ConnectionLaplacianLinearity
import IndexTheory.Connection.ConnectionLaplacianParameter
import IndexTheory.Connection.ConnectionLaplacianVanishing
import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.LocalInverse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The global Minakshisundaram parametrix (degree `m`)

Gluing the local cut-off Gaussian columns by a smooth partition of unity in the centre gives a
form-valued kernel `G s x y : Λᵐ_y → Λᵐ_x` on a closed manifold with
* the heat equation in `x` up to an explicit error `R`,
* (P2) `sup_x ∫ ‖G̃ s x y‖ dy ≤ A` and (P3) `‖R̃ s x y‖ ≤ A s²` for `0 < s ≤ 1`, where `G̃`, `R̃` are
  the Whitney transfers to the fixed fibre `Λᵐ V*`,
* (P4') `∫ ⟨h(x), G s x y b⟩ dx → ⟨h(y), b⟩` as `s → 0⁺`;
* (P1) `(s, x, y) ↦ G̃ s x y` and `(s, x, y) ↦ R̃ s x y` are continuous on `(0, ∞) × M × M`.

The kernel is `G s x y b = ∑ᵢ,ₖ φᵢ(y) · εₖ*(fᵢ(y) b) • Pᵢ(y, εₖ, s)(x)`: a partition of unity `φᵢ` in
the centre, the input `b` expanded in the model basis `εₖ` through the trivialization `fᵢ` at the
`i`-th centre, and the local cut-off Gaussian columns `Pᵢ` of
`exists_local_gaussianColumn_parametrix_P2P4Deg`. No statement about the support of `G` near the
diagonal is made.
-/

noncomputable section

namespace IndexTheory


section WhitneyInputCoordinates
open Bundle Manifold Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Whitney.Data E M)

/-- `J` read in the tangent trivialization at `c` is continuous on the chart domain of `c`. -/
theorem Whitney.Data.continuousOn_Jc (c : M) :
    ContinuousOn (W.Jc c) (chartAt E c).source := by
  rw [continuousOn_clm_apply]
  intro v
  let et := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) c
  have hbase : et.baseSet = (chartAt E c).source := TangentBundle.trivializationAt_baseSet c
  have hsymm : ContinuousOn (fun y : M => et.toOpenPartialHomeomorph.symm (y, v))
      (chartAt E c).source := by
    have h := et.continuousOn_symm
    rw [← hbase]
    refine (et.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuousOn_id.prodMk continuousOn_const) ?_)
    intro y hy
    rw [et.target_eq]
    exact ⟨hy, mem_univ _⟩
  have htm : Continuous (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) W.e) :=
    W.smooth_e.continuous_tangentMap (by simp)
  have hsnd : Continuous (fun u : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n))
      (EuclideanSpace ℝ (Fin W.n)) => u.2) := by
    have := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n))).continuous
    exact continuous_snd.comp this
  refine ((hsnd.comp htm).comp_continuousOn hsymm).congr ?_
  intro y hy
  have hyb : y ∈ et.baseSet := by rw [hbase]; exact hy
  show W.Jc c y v = _
  rw [Whitney.Data.Jc_apply]
  change W.J y (et.symmL ℝ y v) =
    (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) W.e
      (et.toOpenPartialHomeomorph.symm (y, v))).2
  rw [← et.mk_symm hyb v, et.symmL_apply (R := ℝ) hyb]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The `c`-trivialization coordinates of a Whitney-restricted covector: `f_c(y)(ρ_y β) = β ∘ Jc c y`. -/
theorem Whitney.Data.trivializationAt_ρ (m : ℕ) (c : M) {y : M} (hy : y ∈ (chartAt E c).source)
    (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin m]→L[ℝ] ℝ) :
    (trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) c).continuousLinearMapAt ℝ y
        (W.ρ m y β) = β.compContinuousLinearMap (W.Jc c y) := by
  erw [(trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
    (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) c).continuousLinearMapAt_apply_of_mem
    ℝ ⟨hy, Set.mem_univ y⟩]
  erw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply (IM := 𝓘(ℝ, E)) (M := M)
    m c y (W.ρ m y β)]
  ext v
  change β (fun i => W.J y ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) c).symmL ℝ y
    (v i))) = β (fun i => W.Jc c y (v i))
  congr 1
  funext i
  rw [Whitney.Data.Jc_apply]

end WhitneyInputCoordinates

section FibreNormHelpersG
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem inner_smul_right_g (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ)
    (α β : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α (r • β) = r * metricExteriorInnerAt g x α β := by
  rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]

private theorem inner_sum_right_g (g : SmoothRiemannianMetric I M) (x : M) {ι : Type*}
    (s : Finset ι) (α : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (β : ι → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α (∑ i ∈ s, β i) = ∑ i ∈ s, metricExteriorInnerAt g x α (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := inner_smul_right_g g x 0 α 0
    rw [zero_smul, zero_mul] at h
    exact h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, metricExteriorInnerAt_symm,
      metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x (β a),
      metricExteriorInnerAt_symm g x (∑ i ∈ s, β i), ih]

private theorem sqrt_inner_add_le_g (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    Real.sqrt (metricExteriorInnerAt g x (v + w) (v + w)) ≤
      Real.sqrt (metricExteriorInnerAt g x v v) + Real.sqrt (metricExteriorInnerAt g x w w) := by
  have ha := metricExteriorInnerAt_self_nonneg g x v
  have hb := metricExteriorInnerAt_self_nonneg g x w
  have hcs := metricExteriorInnerAt_sq_le g x v w
  have hc : metricExteriorInnerAt g x v w ≤
      Real.sqrt (metricExteriorInnerAt g x v v) * Real.sqrt (metricExteriorInnerAt g x w w) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : metricExteriorInnerAt g x (v + w) (v + w) =
      metricExteriorInnerAt g x v v + 2 * metricExteriorInnerAt g x v w +
        metricExteriorInnerAt g x w w := by
    rw [metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x v (v + w),
      metricExteriorInnerAt_symm g x w (v + w), metricExteriorInnerAt_add_left,
      metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x w v]
    ring
  rw [Real.sqrt_le_left (by positivity), hexp]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private theorem sqrt_inner_smul_g (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ)
    (v : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    Real.sqrt (metricExteriorInnerAt g x (r • v) (r • v)) =
      |r| * Real.sqrt (metricExteriorInnerAt g x v v) := by
  rw [metricExteriorInnerAt_smul_left, inner_smul_right_g, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

private theorem sqrt_inner_sum_le_g (g : SmoothRiemannianMetric I M) (x : M) {ι : Type*}
    (s : Finset ι) (v : ι → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    Real.sqrt (metricExteriorInnerAt g x (∑ i ∈ s, v i) (∑ i ∈ s, v i)) ≤
      ∑ i ∈ s, Real.sqrt (metricExteriorInnerAt g x (v i) (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := sqrt_inner_smul_g g x 0 (0 : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    rw [zero_smul, abs_zero, zero_mul] at h
    rw [h]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_inner_add_le_g g x _ _).trans (add_le_add (le_refl _) ih)

end FibreNormHelpersG

section TransferContinuityP1
open Bundle Manifold Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff BigOperators

/-- Smoothness of the Gaussian time factors on `{time > 0}`. -/
private theorem gk_gaussScalar_contMDiffOn {EX HX X : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X]
    [ChartedSpace HX X] {σ u : X → ℝ} {S : Set X} (hσ : ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ σ S)
    (hu : ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ u S) (hpos : ∀ z ∈ S, 0 < σ z) (d : ℝ) :
    ContMDiffOn IX 𝓘(ℝ, ℝ) ∞
      (fun z => (4 * Real.pi * σ z) ^ (-d / 2) * Real.exp (-u z / (2 * σ z))) S ∧
    ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ (fun z => u z / (2 * σ z ^ 2) - d / (2 * σ z)) S := by
  have hden : ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ (fun z => 2 * σ z) S := contMDiffOn_const.mul hσ
  have hden0 : ∀ z ∈ S, 2 * σ z ≠ 0 := fun z hz => by have := hpos z hz; positivity
  refine ⟨?_, ?_⟩
  · intro z hz
    have h0 : 4 * Real.pi * σ z ≠ 0 := by have := hpos z hz; positivity
    have hr : ContMDiffWithinAt IX 𝓘(ℝ, ℝ) ∞ (fun z => (4 * Real.pi * σ z) ^ (-d / 2)) S z :=
      (Real.contDiffAt_rpow_const_of_ne (p := -d / 2) h0).contMDiffAt.comp_contMDiffWithinAt z
        (contMDiffWithinAt_const.mul (hσ z hz))
    have hq : ContMDiffWithinAt IX 𝓘(ℝ, ℝ) ∞ (fun z => -u z / (2 * σ z)) S z :=
      ((hu z hz).neg).div₀ (hden z hz) (hden0 z hz)
    exact hr.mul (Real.contDiff_exp.contMDiff.contMDiffAt.comp_contMDiffWithinAt z hq)
  · have h1 : ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ (fun z => u z / (2 * σ z ^ 2)) S :=
      hu.div₀ (contMDiffOn_const.mul (hσ.pow 2)) (fun z hz => by have := hpos z hz; positivity)
    have h2 : ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ (fun z => d / (2 * σ z)) S :=
      contMDiffOn_const.div₀ hden hden0
    exact h1.sub h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Whitney.Data E M)

omit [FiniteDimensional ℝ E] in
/-- `ι_x α` read in the trivialization centred at `r (e x₀)`. -/
theorem Whitney.Data.ι_eq_trivializationAt (m : ℕ) {x₀ x : M}
    (hx : x ∈ (chartAt E (W.r (W.e x₀))).source) (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) :
    W.ι m x α = ContinuousAlternatingMap.compContinuousLinearMapCLM (W.Pc x₀ x)
      ((trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) (W.r (W.e x₀)) ⟨x, α⟩).2) := by
  have hbx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (W.r (W.e x₀))).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hP : ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (W.r (W.e x₀))).symmL ℝ x).comp
      (W.Pc x₀ x) = W.P x := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply, Whitney.Data.Pc_apply, W.r_e x]
    exact Trivialization.symmL_continuousLinearMapAt _ hbx _
  erw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply (IM := 𝓘(ℝ, E))
    (M := M) m (W.r (W.e x₀)) x α]
  simp only [Whitney.Data.ι, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  rw [← hP]
  rfl

omit [FiniteDimensional ℝ E] in
/-- A family of covectors that is continuous in the total space has continuous Whitney images. -/
theorem Whitney.Data.continuousOn_ι_family (m : ℕ) {Q : Type*} [TopologicalSpace Q]
    {S : Set (Q × M)} (hS : IsOpen S)
    {σ : Q → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContinuousOn (fun z : Q × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ))) S) :
    ContinuousOn (fun z : Q × M => W.ι m z.2 (σ z.1 z.2)) S := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hb : W.r (W.e z.2) = z.2 := W.r_e z.2
  have hx₀ : z.2 ∈ (chartAt E (W.r (W.e z.2))).source := by
    rw [hb]; exact mem_chart_source E z.2
  let tr := trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
    (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) (W.r (W.e z.2))
  have hsrc : (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ)) ∈ tr.source :=
    tr.mem_source.mpr ⟨hx₀, mem_univ _⟩
  have hσz : ContinuousAt (fun w : Q × M => (⟨w.2, σ w.1 w.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ))) z := hσ.continuousAt (hS.mem_nhds hz)
  have htr : ContinuousAt tr (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ)) :=
    tr.continuousOn.continuousAt (tr.open_source.mem_nhds hsrc)
  have hcoord : ContinuousAt (fun w : Q × M => (tr ⟨w.2, σ w.1 w.2⟩).2) z :=
    continuous_snd.continuousAt.comp (ContinuousAt.comp (f := fun w : Q × M =>
      (⟨w.2, σ w.1 w.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ))) htr hσz)
  have hP := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin W.n)) (F := E) (G := ℝ) (ι := Fin m)).continuousAt.comp
      ((W.continuousAt_Pc z.2).comp (continuousAt_snd (p := z)))
  have hO : (Prod.snd ⁻¹' (chartAt E (W.r (W.e z.2))).source : Set (Q × M)) ∈ 𝓝 z :=
    continuous_snd.continuousAt.preimage_mem_nhds ((chartAt E _).open_source.mem_nhds hx₀)
  exact (hP.clm_apply hcoord).congr (Filter.eventuallyEq_of_mem hO
    fun w hw => (W.ι_eq_trivializationAt m hw (σ w.1 w.2)).symm)

omit [FiniteDimensional ℝ E] in
/-- **Joint continuity of a transferred kernel built from columns.** If
`K s x y b = ∑ₚ (φₚ(y) · cₚ(y) b) • σₚ(s, y)(x)` with continuous cutoffs `φₚ` supported in open
sets `Oₚ`, input coordinates `cₚ` continuous on `Oₚ` after restriction `ρ_y`, and columns `σₚ`
continuous in the total space over `{s > 0, y ∈ Oₚ}`, then `(s, x, y) ↦ K̃_s(x, y)` is continuous
on `(0, ∞) × M × M`. -/
theorem Whitney.Data.continuousOn_transfer_of_sum (m : ℕ) {ι : Type*} (T : Finset ι)
    (φ : ι → M → ℝ) (hφ : ∀ p ∈ T, Continuous (φ p)) (O : ι → Set M)
    (hO : ∀ p ∈ T, IsOpen (O p)) (hsub : ∀ p ∈ T, tsupport (φ p) ⊆ O p)
    (cf : ι → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (hcf : ∀ p ∈ T, ContinuousOn (fun y => (cf p y).comp (W.ρ m y)) (O p))
    (σ : ι → ℝ → M → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
    (hσ : ∀ p ∈ T, ContinuousOn (fun z : (ℝ × M) × M => (⟨z.2, σ p z.1.1 z.1.2 z.2⟩ :
      TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)))
      {z | 0 < z.1.1 ∧ z.1.2 ∈ O p})
    (Kf : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))
    (hK : ∀ s x y b, @Eq (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (Kf s x y b)
      (∑ p ∈ T, (φ p y * cf p y b) • σ p s y x)) :
    ContinuousOn (fun q : ℝ × M × M => W.transfer m (Kf q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin m]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite
  rw [continuousOn_clm_apply]
  intro β
  have heq : ∀ q : ℝ × M × M, W.transfer m (Kf q.1) q.2.1 q.2.2 β = ∑ p ∈ T, φ p q.2.2 •
      ((cf p q.2.2).comp (W.ρ m q.2.2) β • W.ι m q.2.1 (σ p q.1 q.2.2 q.2.1)) := by
    intro q
    change W.ι m q.2.1 (Kf q.1 q.2.1 q.2.2 (W.ρ m q.2.2 β)) = _
    rw [hK]
    refine (map_sum (W.ι m q.2.1) _ _).trans ?_
    exact Finset.sum_congr rfl (fun p _ => (map_smul (W.ι m q.2.1) _ _).trans (mul_smul _ _ _))
  refine ContinuousOn.congr ?_ (fun q _ => heq q)
  refine continuousOn_finsetSum _ (fun p hp => ?_)
  have hSo : IsOpen {z : (ℝ × M) × M | 0 < z.1.1 ∧ z.1.2 ∈ O p} :=
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_fst)).inter
      ((hO p hp).preimage (continuous_snd.comp continuous_fst))
  have hc : ContinuousOn (fun q : ℝ × M × M => (cf p q.2.2).comp (W.ρ m q.2.2) β)
      ((Ioi 0 ×ˢ univ) ∩ (fun q : ℝ × M × M => q.2.2) ⁻¹' O p) :=
    ((hcf p hp).clm_apply continuousOn_const).comp (continuous_snd.comp continuous_snd).continuousOn
      (fun q hq => hq.2)
  have hv0 := W.continuousOn_ι_family m (Q := ℝ × M) hSo (σ := fun w x => σ p w.1 w.2 x) (hσ p hp)
  have hmap : Continuous (fun q : ℝ × M × M => ((q.1, q.2.2), q.2.1)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd)
  have hmaps : MapsTo (fun q : ℝ × M × M => ((q.1, q.2.2), q.2.1))
      ((Ioi 0 ×ˢ univ) ∩ (fun q : ℝ × M × M => q.2.2) ⁻¹' O p)
      {z : (ℝ × M) × M | 0 < z.1.1 ∧ z.1.2 ∈ O p} :=
    fun q hq => ⟨hq.1.1, hq.2⟩
  have hv1 := hv0.comp hmap.continuousOn hmaps
  have hv : ContinuousOn (fun q : ℝ × M × M => W.ι m q.2.1 (σ p q.1 q.2.2 q.2.1))
      ((Ioi 0 ×ˢ univ) ∩ (fun q : ℝ × M × M => q.2.2) ⁻¹' O p) := hv1
  have hcv := hc.smul hv
  have hpr : Continuous (fun q : ℝ × M × M => q.2.2) := continuous_snd.comp continuous_snd
  intro q hq
  by_cases hqO : q.2.2 ∈ O p
  · have hmem : (Ioi 0 ×ˢ univ) ∩ (fun q : ℝ × M × M => q.2.2) ⁻¹' O p ∈ 𝓝[Ioi 0 ×ˢ univ] q :=
      inter_mem_nhdsWithin _ (hpr.continuousAt.preimage_mem_nhds ((hO p hp).mem_nhds hqO))
    exact ((((hφ p hp).comp hpr).continuousAt.continuousWithinAt).smul
      (hcv q ⟨hq, hqO⟩)).mono_of_mem_nhdsWithin hmem
  · have hz0 : q.2.2 ∉ tsupport (φ p) := fun h => hqO (hsub p hp h)
    have hev : φ p =ᶠ[𝓝 q.2.2] 0 := notMem_tsupport_iff_eventuallyEq.mp hz0
    have hev' : (fun w : ℝ × M × M => φ p w.2.2 •
        ((cf p w.2.2).comp (W.ρ m w.2.2) β • W.ι m w.2.1 (σ p w.1 w.2.2 w.2.1))) =ᶠ[𝓝 q]
        fun _ => 0 := by
      filter_upwards [hpr.continuousAt.preimage_mem_nhds hev] with w hw
      simp only [mem_preimage, Pi.zero_apply] at hw
      rw [hw, zero_smul]
    exact (continuousAt_const.congr hev'.symm).continuousWithinAt

end TransferContinuityP1


section GlobalHelpers
open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The heat generator kills the zero section. -/
private theorem rawLap_zero_sec (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    rawBundleConnLap g ((LeviCivita g).alternating m)
      (fun y => (0 : TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ)) x = 0 := by
  have hz2 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, (0 : TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ)⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) x :=
    (contMDiff_zeroSection ℝ (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)).contMDiffAt
  have h0 := rawBundleConnLap_const_smul_at g ((LeviCivita g).alternating m) inferInstance
    (σ := fun y => (0 : TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ)) (x := x) hz2 0
  rw [zero_smul, zero_smul] at h0
  exact h0

/-- Linearity of the pointwise heat generator over finite linear combinations of `C²` sections. -/
private theorem rawLap_sum_smul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ι : Type*}
    (S : Finset ι) (a : ι → ℝ) (σ : ι → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
    (x : M)
    (hσ : ∀ i ∈ S, a i ≠ 0 → ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, σ i y⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)))) :
    rawBundleConnLap g ((LeviCivita g).alternating m) (fun y => ∑ i ∈ S, a i • σ i y) x =
      ∑ i ∈ S, a i • rawBundleConnLap g ((LeviCivita g).alternating m) (σ i) x := by
  classical
  have hterm : ∀ i ∈ S, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, a i • σ i y⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) := by
    intro i hi
    by_cases ha : a i = 0
    · simp only [ha, zero_smul]
      exact contMDiff_zeroSection ℝ (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)
    · exact contMDiff_const.smul_bundle (hσ i hi ha)
  have hlin : ∀ i ∈ S, rawBundleConnLap g ((LeviCivita g).alternating m) (fun y => a i • σ i y) x =
      a i • rawBundleConnLap g ((LeviCivita g).alternating m) (σ i) x := by
    intro i hi
    by_cases ha : a i = 0
    · have h0 : (fun y => a i • σ i y) = fun y => (0 : TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ) := by
        funext y; rw [ha, zero_smul]
      rw [h0, ha, zero_smul]
      exact rawLap_zero_sec g x
    · exact rawBundleConnLap_const_smul_at g ((LeviCivita g).alternating m) inferInstance
        (((hσ i hi ha) x).of_le (by simp)) (a i)
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact rawLap_zero_sec g x
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    have hS : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, ∑ i ∈ S, a i • σ i y⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) :=
      contMDiff_id.sum_bundle S (fun i hi => hterm i (Finset.mem_insert_of_mem hi))
    have hadd := rawBundleConnLap_add_at g ((LeviCivita g).alternating m) inferInstance
      (σ := fun y => a j • σ j y) (τ := fun y => ∑ i ∈ S, a i • σ i y) (x := x)
      (((hterm j (Finset.mem_insert_self j S)) x).of_le (by simp)) ((hS x).of_le (by simp))
    rw [show (fun y => a j • σ j y + ∑ i ∈ S, a i • σ i y) =
      (fun y => a j • σ j y) + (fun y => ∑ i ∈ S, a i • σ i y) from rfl, hadd,
      hlin j (Finset.mem_insert_self j S),
      ih (fun i hi ha => hσ i (Finset.mem_insert_of_mem hi) ha)
        (fun i hi => hterm i (Finset.mem_insert_of_mem hi))
        (fun i hi => hlin i (Finset.mem_insert_of_mem hi))]

end GlobalHelpers


section GlobalParametrixDeg
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
private abbrev globalParametrixTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [globalParametrixTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
private local instance gpComplete : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance gpFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance gpMeasM : MeasurableSpace M := borel M
private local instance gpBorelM : BorelSpace M := ⟨rfl⟩



/-! ### Gluing lemmas for kernels given as finite sums of columns

Throughout, `G s x y b = ∑ₚ (φₚ(y) · wₚ(y) b) • Fₚ(s, y)(x)` with cutoffs `φₚ` in the centre
variable, input functionals `wₚ(y)` and columns `Fₚ(s, y)`. -/

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [globalParametrixTangentContinuity (E := E) (M := M)] in
/-- **Heat equation for a glued kernel.** If every column with nonzero weight is a smooth
section and has time derivative `dFₚ`, then the glued kernel solves the heat equation with error the
glued column residuals `dFₚ − (Δ_raw Fₚ − K Fₚ)`. -/
theorem gp_heat_of_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    {ι : Type*} (T : Finset ι) (φ : ι → M → ℝ) (w : ι → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (F dF : ι → ℝ → M → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
    (G R : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))
    (hG : ∀ s x y b, @Eq (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (G s x y b)
      (∑ p ∈ T, (φ p y * w p y b) • F p s y x))
    (hR : ∀ s x y b, @Eq (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (R s x y b)
      (∑ p ∈ T, (φ p y * w p y b) • (dF p s y x -
        (rawBundleConnLap g ((LeviCivita g).alternating m) (F p s y) x - K x (F p s y x)))))
    {s : ℝ} {y : M}
    (hsm : ∀ p ∈ T, φ p y ≠ 0 → ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, F p s y x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))))
    (hder : ∀ p ∈ T, ∀ x : M, HasDerivAt (fun s' => F p s' y x) (dF p s y x) s)
    (b : E [⋀^Fin m]→L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) ∧
      ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (fun s' => G s' x y b)
        (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) _
          (R s x y b)
          (rawBundleConnLap g ((LeviCivita g).alternating m)
            (fun x' => G s x' y b) x - K x (G s x y b))) s := by
  classical
  have hsm' : ∀ p ∈ T, φ p y * w p y b ≠ 0 →
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun x => (⟨x, F p s y x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) := fun p hp ha =>
    hsm p hp (fun h0 => ha (by rw [h0, zero_mul]))
  refine ⟨?_, ?_⟩
  · have heq : (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) =
        fun x => ⟨x, ∑ p ∈ T, (φ p y * w p y b) • F p s y x⟩ := by
      funext x; rw [hG]
    rw [heq]
    apply contMDiff_id.sum_bundle
    intro p hp
    by_cases ha : φ p y * w p y b = 0
    · simp only [ha, zero_smul]
      exact contMDiff_zeroSection ℝ (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)
    · exact contMDiff_const.smul_bundle (hsm' p hp ha)
  · intro x
    have hder1 : HasDerivAt (fun s' => ∑ p ∈ T, (φ p y * w p y b) • F p s' y x)
        (∑ p ∈ T, (φ p y * w p y b) • dF p s y x) s :=
      HasDerivAt.fun_sum (fun p hp => (hder p hp x).const_smul (φ p y * w p y b))
    have hder2 : HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
        (fun s' => G s' x y b) (∑ p ∈ T, (φ p y * w p y b) • dF p s y x) s :=
      hder1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' => hG s' x y b)
    convert hder2 using 1
    have hL : rawBundleConnLap g ((LeviCivita g).alternating m) (fun x' => G s x' y b) x =
        ∑ p ∈ T, (φ p y * w p y b) •
          rawBundleConnLap g ((LeviCivita g).alternating m) (F p s y) x := by
      rw [show (fun x' => G s x' y b) = fun x' => ∑ p ∈ T, (φ p y * w p y b) • F p s y x' from
        funext fun x' => hG s x' y b]
      exact rawLap_sum_smul g T (fun p => φ p y * w p y b) (fun p => F p s y) x hsm'
    rw [hR, hL, hG, map_sum]
    simp only [map_smul, smul_sub, Finset.sum_sub_distrib]
    abel

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [globalParametrixTangentContinuity (E := E) (M := M)] in
/-- **Pointwise bound of a transferred glued kernel.** With `‖ι_x α‖ ≤ Cι |α|_g` and
`|wₚ(y)(ρ_y β)| ≤ Lₚ ‖β‖` where `φₚ(y) ≠ 0`, the transfer is bounded by
`∑ₚ φₚ(y) |Fₚ(s, y)(x)|_g Lₚ Cι`. -/
theorem gp_norm_transfer_le_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (W : Whitney.Data E M)
    {ι : Type*} (T : Finset ι) (φ : ι → M → ℝ) (w : ι → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (F : ι → ℝ → M → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
    (G : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))
    (hG : ∀ s x y b, @Eq (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (G s x y b)
      (∑ p ∈ T, (φ p y * w p y b) • F p s y x))
    {Cι : ℝ} (hCι : 0 ≤ Cι) (hι : ∀ (x : M) (α : E [⋀^Fin m]→L[ℝ] ℝ),
      ‖W.ι m x α‖ ≤ Cι * Real.sqrt (metricExteriorInnerAt g x α α))
    (L : ι → ℝ) (hL0 : ∀ p, 0 ≤ L p) (hφ0 : ∀ p y, 0 ≤ φ p y)
    (hw : ∀ p ∈ T, ∀ (y : M) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin m]→L[ℝ] ℝ), φ p y ≠ 0 →
      |w p y (W.ρ m y β)| ≤ L p * ‖β‖) (s : ℝ) (x y : M) :
    ‖W.transfer m (G s) x y‖ ≤ ∑ p ∈ T, (φ p y *
      Real.sqrt (metricExteriorInnerAt g x (F p s y x) (F p s y x))) * (L p * Cι) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun p _ =>
    mul_nonneg (mul_nonneg (hφ0 p y) (Real.sqrt_nonneg _)) (mul_nonneg (hL0 p) hCι)))
  intro β
  change ‖W.ι m x (G s x y (W.ρ m y β))‖ ≤ _
  refine (hι x _).trans ?_
  rw [hG]
  refine (mul_le_mul_of_nonneg_left (sqrt_inner_sum_le_g g x T _) hCι).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  rw [sqrt_inner_smul_g]
  by_cases hφy : φ p y = 0
  · rw [hφy, zero_mul, abs_zero, zero_mul, mul_zero, zero_mul, zero_mul]
  · have h1 := hw p hp y β hφy
    rw [abs_mul, abs_of_nonneg (hφ0 p y)]
    calc Cι * (φ p y * |w p y (W.ρ m y β)| *
          Real.sqrt (metricExteriorInnerAt g x (F p s y x) (F p s y x)))
        ≤ Cι * (φ p y * (L p * ‖β‖) *
          Real.sqrt (metricExteriorInnerAt g x (F p s y x) (F p s y x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (hφ0 p y)) (Real.sqrt_nonneg _)) hCι
      _ = φ p y * Real.sqrt (metricExteriorInnerAt g x (F p s y x) (F p s y x)) *
          (L p * Cι) * ‖β‖ := by ring

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [globalParametrixTangentContinuity (E := E) (M := M)] in
/-- **Weak initial condition for a glued kernel.** If every column with nonzero weight tends weakly
to `vₚ` and the weighted centre values add up to `b`, the glued kernel tends weakly to `b`. -/
theorem gp_weak_initial_of_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {ι : Type*} (T : Finset ι) (φ : ι → M → ℝ) (w : ι → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (F : ι → ℝ → M → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
    (G : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))
    (hG : ∀ s x y b, @Eq (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (G s x y b)
      (∑ p ∈ T, (φ p y * w p y b) • F p s y x))
    (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M m)
    (v : ι → TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ)
    (hcont : ∀ p ∈ T, φ p y * w p y b ≠ 0 → ∀ s : ℝ, 0 < s →
      Continuous (fun x => metricExteriorInnerAt g x (h x) (F p s y x)))
    (hlim : ∀ p ∈ T, φ p y * w p y b ≠ 0 →
      Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (F p s y x)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
        (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) (v p))))
    (hval : @Eq (TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ)
      (∑ p ∈ T, (φ p y * w p y b) • v p) b) :
    Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b)) := by
  classical
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  have hpoint : ∀ s : ℝ, 0 < s →
      ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g =
        ∑ p ∈ T, (φ p y * w p y b) * ∫ x, metricExteriorInnerAt g x (h x) (F p s y x)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g := by
    intro s hs
    have hpt : (fun x => metricExteriorInnerAt g x (h x) (G s x y b)) =
        fun x => ∑ p ∈ T, (φ p y * w p y b) * metricExteriorInnerAt g x (h x) (F p s y x) := by
      funext x
      rw [hG, inner_sum_right_g]
      exact Finset.sum_congr rfl (fun p _ => inner_smul_right_g g x _ _ _)
    rw [hpt, integral_finsetSum]
    · exact Finset.sum_congr rfl (fun p _ => integral_const_mul _ _)
    · intro p hp
      by_cases ha : φ p y * w p y b = 0
      · simp only [ha, zero_mul]
        exact integrable_zero _ _ _
      · exact ((hcont p hp ha s hs).integrable_of_hasCompactSupport
          (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))).const_mul _
  have hval' : metricExteriorInnerAt g y (h y) b =
      ∑ p ∈ T, (φ p y * w p y b) * metricExteriorInnerAt g y (h y) (v p) := by
    conv_lhs => rw [← hval]
    rw [inner_sum_right_g]
    exact Finset.sum_congr rfl (fun p _ => inner_smul_right_g g y _ _ _)
  have hev : (fun s : ℝ => ∑ p ∈ T, (φ p y * w p y b) *
      ∫ x, metricExteriorInnerAt g x (h x) (F p s y x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) =ᶠ[𝓝[>] 0]
      (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) :=
    eventually_nhdsWithin_of_forall (fun s hs => (hpoint s hs).symm)
  refine Tendsto.congr' hev ?_
  rw [hval']
  apply tendsto_finsetSum
  intro p hp
  by_cases ha : φ p y * w p y b = 0
  · simp only [ha, zero_mul]
    exact tendsto_const_nhds
  · exact (hlim p hp ha).const_mul _

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [globalParametrixTangentContinuity (E := E) (M := M)] in
/-- **Centre values of a glued kernel.** Expanding `b` in the model basis through the
trivializations at the centres and summing against a partition of unity recovers `b`. -/
theorem gp_centre_sum {ι : Type*} [Fintype ι] (c : ι → M) (φ : ι → M → ℝ) (y : M)
    (b : E [⋀^Fin m]→L[ℝ] ℝ) (h1 : ∑ i, φ i y = 1)
    (hbase : ∀ i, φ i y ≠ 0 → y ∈ (trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) (c i)).baseSet) :
    @Eq (TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ)
      (∑ p : ι × Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)),
        (φ p.1 y * (Module.finBasis ℝ (E [⋀^Fin m]→L[ℝ] ℝ)).coord p.2
          ((trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) (c p.1)).continuousLinearMapAt
              ℝ y b)) •
          (trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) (c p.1)).symmL ℝ y
            ((Module.finBasis ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) p.2)) b := by
  classical
  let ε := Module.finBasis ℝ (E [⋀^Fin m]→L[ℝ] ℝ)
  let b' : TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ := b
  show _ = b'
  rw [Fintype.sum_prod_type]
  have hi : ∀ i, @Eq (TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ)
      (∑ k, (φ i y * ε.coord k ((trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) (c i)).continuousLinearMapAt
            ℝ y b)) •
        (trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) (c i)).symmL ℝ y (ε k))
      (φ i y • b') := by
    intro i
    by_cases hφ : φ i y = 0
    · simp only [hφ, zero_mul, zero_smul, Finset.sum_const_zero]
      try rfl
    · let tr := trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) (c i)
      have hsum : ∑ k, ε.coord k (tr.continuousLinearMapAt ℝ y b) • ε k =
          tr.continuousLinearMapAt ℝ y b := by
        simpa only [Module.Basis.coord_apply] using ε.sum_repr (tr.continuousLinearMapAt ℝ y b)
      have hback : @Eq (TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ)
          (tr.symmL ℝ y (tr.continuousLinearMapAt ℝ y b)) b' :=
        tr.symmL_continuousLinearMapAt (R := ℝ) (hbase i hφ) b
      calc ∑ k, (φ i y * ε.coord k (tr.continuousLinearMapAt ℝ y b)) • tr.symmL ℝ y (ε k)
          = φ i y • tr.symmL ℝ y (∑ k, ε.coord k (tr.continuousLinearMapAt ℝ y b) • ε k) := by
            rw [map_sum, Finset.smul_sum]
            exact Finset.sum_congr rfl (fun k _ => by rw [map_smul, smul_smul])
        _ = φ i y • b' := by rw [hsum, hback]
  rw [Finset.sum_congr rfl (fun i _ => hi i), ← Finset.sum_smul, h1, one_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [globalParametrixTangentContinuity (E := E) (M := M)] in
/-- **Joint smoothness in time, centre and point** of a cut-off Gaussian column and of its
explicit heat residual, over `{s > 0, centre ∈ V}`. -/
theorem gp_colRes_contMDiffOn_time (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    (N : ℕ) {V : Set M} (hV : IsOpen V) {e : M → M → ℝ} {χ : M → ℝ}
    {C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ}
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    (a : E [⋀^Fin m]→L[ℝ] ℝ) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × M) × M => (⟨z.2, bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1.2)
        (fun j q => χ q ^ 2 • C z.1.2 a j q) N z.1.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)))
      {z | 0 < z.1.1 ∧ z.1.2 ∈ V} ∧
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × M) × M => (⟨z.2,
        ((4 * Real.pi * z.1.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e z.1.2 z.2 / (2 * z.1.1))) •
          ((e z.1.2 z.2 / (2 * z.1.1 ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * z.1.1)) •
              (∑ k ∈ Finset.range (N + 1), z.1.1 ^ k • (χ z.2 ^ 2 • C z.1.2 a k z.2)) +
            ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * z.1.1 ^ (k - 1)) • (χ z.2 ^ 2 • C z.1.2 a k z.2)) -
          (rawBundleConnLap g ((LeviCivita g).alternating m)
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1.2)
                (fun j q => χ q ^ 2 • C z.1.2 a j q) N z.1.1) z.2 -
            K z.2 (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1.2)
                (fun j q => χ q ^ 2 • C z.1.2 a j q) N z.1.1 z.2))⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)))
      {z | 0 < z.1.1 ∧ z.1.2 ∈ V} := by
  let S : Set ((ℝ × M) × M) := {z | 0 < z.1.1 ∧ z.1.2 ∈ V}
  have hS : IsOpen S := (isOpen_Ioi.preimage (continuous_fst.comp continuous_fst)).inter
    (hV.preimage (continuous_snd.comp continuous_fst))
  have hs : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × M) × M => z.1.1) S := (contMDiff_fst.comp contMDiff_fst).contMDiffOn
  have heS : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × M) × M => e z.1.2 z.2) S :=
    he.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun z hz => ⟨hz.2, mem_univ _⟩)
  have hsc := gk_gaussScalar_contMDiffOn hs heS (fun z hz => hz.1) (Module.finrank ℝ E : ℝ)
  have hb : ∀ k : ℕ, ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × M) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.2 a k z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) S := by
    intro k
    have hι : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E))
        ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E)) ∞
        (fun z : (ℝ × M) × M => ((z.1.2, a), z.2)) :=
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_const).prodMk contMDiff_snd
    exact (hβ k).comp hι.contMDiffOn (fun z hz => ⟨⟨hz.2, mem_univ _⟩, mem_univ _⟩)
  have hsum : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × M) × M => (⟨z.2, ∑ k ∈ Finset.range (N + 1),
        z.1.1 ^ k • (χ z.2 ^ 2 • C z.1.2 a k z.2)⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) S :=
    contMDiff_snd.contMDiffOn.sum_bundle _ (fun k _ => (hs.pow k).smul_bundle (hb k))
  have hcol : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × M) × M => (⟨z.2, bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1.2)
        (fun j q => χ q ^ 2 • C z.1.2 a j q) N z.1.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) S :=
    hsc.1.smul_bundle hsum
  refine ⟨hcol, ?_⟩
  have hdsum : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × M) × M => (⟨z.2, ∑ k ∈ Finset.range (N + 1),
        ((k : ℝ) * z.1.1 ^ (k - 1)) • (χ z.2 ^ 2 • C z.1.2 a k z.2)⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) S :=
    contMDiff_snd.contMDiffOn.sum_bundle _ (fun k _ =>
      (contMDiffOn_const.mul (hs.pow (k - 1))).smul_bundle (hb k))
  have hdcol := hsc.1.smul_bundle ((hsc.2.smul_bundle hsum).add_bundle hdsum)
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hΔ := contMDiffOn_rawBundleConnLap_partial (IP := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g
    ((LeviCivita g).alternating m) inferInstance hS
    (σ := fun p : ℝ × M => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p.2)
      (fun j q => χ q ^ 2 • C p.2 a j q) N p.1) hcol
  have hKs : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))) ∞
      (fun z : (ℝ × M) × M => (⟨z.2, K z.2⟩ : TotalSpace
        ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))
        (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) :=
    K.contMDiff.comp contMDiff_snd
  have hpot := hKs.contMDiffOn.clm_bundle_apply (F₂ := E [⋀^Fin m]→L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) hcol
  have hL := hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hpot)
  have hr := hdcol.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hL)
  refine hr.congr (fun z _ => ?_)
  simp only [neg_one_smul, ← sub_eq_add_neg]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [globalParametrixTangentContinuity (E := E) (M := M)] in
/-- The shifted heat generator `c₁ − (Δ_raw − K)` commutes with finite linear combinations of
smooth sections. -/
theorem gp_shiftedGen_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    (c₁ : ℝ) {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (τ : ι → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
    (hτ : ∀ i ∈ S, a i ≠ 0 → ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, τ i y⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)))) (x : M) :
    c₁ • (∑ i ∈ S, a i • τ i x) - (rawBundleConnLap g ((LeviCivita g).alternating m)
      (fun y => ∑ i ∈ S, a i • τ i y) x - K x (∑ i ∈ S, a i • τ i x)) =
      ∑ i ∈ S, a i • (c₁ • τ i x - (rawBundleConnLap g ((LeviCivita g).alternating m) (τ i) x -
        K x (τ i x))) := by
  rw [rawLap_sum_smul g S a τ x hτ, map_sum]
  simp only [map_smul, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, smul_smul, mul_comm c₁]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [globalParametrixTangentContinuity (E := E) (M := M)] in
/-- The shifted heat generator preserves smooth sections. -/
theorem gp_shiftedGen_smooth (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    (c₁ : ℝ) {τ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ}
    (hτ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, τ y⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)))) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, c₁ • τ y - (rawBundleConnLap g ((LeviCivita g).alternating m) τ y -
        K y (τ y))⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) := by
  have hΔ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, rawBundleConnLap g ((LeviCivita g).alternating m) τ y⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) :=
    contMDiffOn_univ.mp (contMDiffOn_rawBundleConnLap g ((LeviCivita g).alternating m)
      inferInstance isOpen_univ hτ.contMDiffOn)
  have hK : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, K y (τ y)⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) :=
    K.contMDiff.clm_bundle_apply hτ
  have h := (contMDiff_const (c := c₁)).smul_bundle hτ |>.add_bundle
    ((contMDiff_const (c := (-1 : ℝ))).smul_bundle
      (hΔ.add_bundle ((contMDiff_const (c := (-1 : ℝ))).smul_bundle hK)))
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [globalParametrixTangentContinuity (E := E) (M := M)] in
/-- **Joint smoothness of a glued column** in time and point. -/
theorem gp_joint_of_sum {ι : Type*} (T : Finset ι) (φ : ι → M → ℝ)
    (w : ι → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (F : ι → ℝ → M → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
    (G : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))
    (hG : ∀ s x y b, @Eq (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (G s x y b)
      (∑ p ∈ T, (φ p y * w p y b) • F p s y x)) (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ)
    (hF : ∀ p ∈ T, φ p y ≠ 0 →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun z : ℝ × M => (⟨z.2, F p z.1 y z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) := by
  have heq : (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) =
      fun z => ⟨z.2, ∑ p ∈ T, (φ p y * w p y b) • F p z.1 y z.2⟩ := by
    funext z; rw [hG]
  rw [heq]
  apply contMDiff_snd.contMDiffOn.sum_bundle
  intro p hp
  by_cases hφy : φ p y = 0
  · simp only [hφy, zero_mul, zero_smul]
    exact ((contMDiff_zeroSection ℝ (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)).comp
      contMDiff_snd).contMDiffOn
  · exact contMDiffOn_const.smul_bundle (hF p hp hφy)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [globalParametrixTangentContinuity (E := E) (M := M)] in
/-- **Second shifted generator of a glued column.** -/
theorem gp_iterate_of_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    (W : Whitney.Data E M) (c₁ : ℝ) {ι : Type*} (T : Finset ι) (φ : ι → M → ℝ)
    (w : ι → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (F : ι → ℝ → M → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
    (G : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))
    (hG : ∀ s x y b, @Eq (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (G s x y b)
      (∑ p ∈ T, (φ p y * w p y b) • F p s y x))
    (L B : ι → ℝ) (hL0 : ∀ p, 0 ≤ L p)
    (hφ0 : ∀ p y, 0 ≤ φ p y) (hφ1 : ∀ p y, φ p y ≤ 1)
    (hw : ∀ p ∈ T, ∀ (y : M) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin m]→L[ℝ] ℝ), φ p y ≠ 0 →
      |w p y (W.ρ m y β)| ≤ L p * ‖β‖)
    (s : ℝ) (y x : M) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin m]→L[ℝ] ℝ)
    (hsm : ∀ p ∈ T, φ p y ≠ 0 →
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun x' => (⟨x', F p s y x'⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))))
    (hB : ∀ p ∈ T, φ p y ≠ 0 →
      let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
        c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x))
      metricExteriorInnerAt g x ((Λ₀^[2]) (F p s y) x) ((Λ₀^[2]) (F p s y) x) ≤ B p) :
    let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x))
    Real.sqrt (metricExteriorInnerAt g x ((Λ₀^[2]) (fun x' => G s x' y (W.ρ m y β)) x)
      ((Λ₀^[2]) (fun x' => G s x' y (W.ρ m y β)) x)) ≤
      (∑ p ∈ T, Real.sqrt (B p) * L p) * ‖β‖ := by
  intro Λ₀
  let a : ι → ℝ := fun p => φ p y * w p y (W.ρ m y β)
  have hsm' : ∀ p ∈ T, a p ≠ 0 →
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun x' => (⟨x', F p s y x'⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) := fun p hp ha =>
    hsm p hp (fun h0 => ha (by simp only [a, h0, zero_mul]))
  have hσ : (fun x' => G s x' y (W.ρ m y β)) = fun x' => ∑ p ∈ T, a p • F p s y x' :=
    funext fun x' => hG s x' y (W.ρ m y β)
  have h1 : Λ₀ (fun x' => G s x' y (W.ρ m y β)) =
      fun x' => ∑ p ∈ T, a p • Λ₀ (F p s y) x' := by
    rw [hσ]
    funext x'
    exact gp_shiftedGen_sum g K c₁ T a (fun p => F p s y) hsm' x'
  have h2 : Λ₀ (Λ₀ (fun x' => G s x' y (W.ρ m y β))) =
      fun x' => ∑ p ∈ T, a p • Λ₀ (Λ₀ (F p s y)) x' := by
    rw [h1]
    funext x'
    exact gp_shiftedGen_sum g K c₁ T a (fun p => Λ₀ (F p s y))
      (fun p hp ha => gp_shiftedGen_smooth g K c₁ (hsm' p hp ha)) x'
  show Real.sqrt (metricExteriorInnerAt g x (Λ₀ (Λ₀ (fun x' => G s x' y (W.ρ m y β))) x)
    (Λ₀ (Λ₀ (fun x' => G s x' y (W.ρ m y β))) x)) ≤ _
  rw [h2]
  refine (sqrt_inner_sum_le_g g x T _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  rw [sqrt_inner_smul_g]
  by_cases hφy : φ p y = 0
  · simp only [a, hφy, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hL0 p)) (norm_nonneg _)
  · have ha : |a p| ≤ L p * ‖β‖ := by
      simp only [a]
      rw [abs_mul, abs_of_nonneg (hφ0 p y)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hφ1 p y)).trans (hw p hp y β hφy)
    have hb : Real.sqrt (metricExteriorInnerAt g x (Λ₀ (Λ₀ (F p s y)) x)
        (Λ₀ (Λ₀ (F p s y)) x)) ≤ Real.sqrt (B p) := Real.sqrt_le_sqrt (hB p hp hφy)
    calc |a p| * Real.sqrt (metricExteriorInnerAt g x (Λ₀ (Λ₀ (F p s y)) x)
          (Λ₀ (Λ₀ (F p s y)) x))
        ≤ (L p * ‖β‖) * Real.sqrt (B p) :=
          mul_le_mul ha hb (Real.sqrt_nonneg _) (mul_nonneg (hL0 p) (norm_nonneg _))
      _ = Real.sqrt (B p) * L p * ‖β‖ := by ring


/-- **The global Gaussian-column (Minakshisundaram) parametrix in degree `m`.** Suppose that near
every point `c` the jointly smooth heat coefficients `C c` of the heat generator
`L = rawBundleConnLap (LC.alternating m) − K` are given on the standard diagonal inverse branch,
with centre values the inputs in the trivialization at `c` and the exact last-source residual.
Then there are kernels `G s x y, R s x y : Λᵐ_y → Λᵐ_x` such that
* for `s > 0` every column `x ↦ G s x y b` is a smooth section and
  `∂ₛ G s x y b = R s x y b + L (G s · y b) x` (heat equation with explicit error `R`);
* (P2) `∫ ‖G̃ s x y‖ dy ≤ A` and (P3) `‖R̃ s x y‖ ≤ A s²` for `0 < s ≤ 1`, where `G̃ = W.transfer`;
* (P4') `∫ ⟨h(x), G s x y b⟩ dx → ⟨h(y), b⟩` as `s → 0⁺` for every smooth form `h`;
* (P1) `(s, x, y) ↦ G̃ s x y` and `(s, x, y) ↦ R̃ s x y` are continuous on `(0, ∞) × M × M`;
* support: `G s x y = R s x y = 0` unless `(y, x)` lies in the given open neighbourhood `O` of the
  diagonal;
* (P2, columns in the point variable) `∫ ‖G̃ s x y‖ dx ≤ A` for `0 < s ≤ 1`;
* the columns of `G` and `R` are jointly smooth in time and point for `s > 0`;
* (P3, iterate) `|(c₁ − L)² R_s(·, y)(ρ_y β)| ≤ A ‖β‖` pointwise for `0 < s ≤ 1`. -/
theorem exists_global_gaussianParametrixDeg_rate
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g) (W : Whitney.Data E M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    (hpkg : ∀ c : M, ∃ D : Set (M × M), IsOpen D ∧ (c, c) ∈ D ∧
      D ⊆ (standardDiagonalInverseBranch g hEnorm c).dom ∧
      ∃ C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ,
        (∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
          (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
              (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)))
          {z | (z.1.1, z.2) ∈ D}) ∧
        (∀ p : M, (p, p) ∈ D → ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, C p a 0 p =
          (trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) c).symmL ℝ p a) ∧
        ∀ z ∈ D, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
          deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
              (branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1))
              (fun j => C z.1 a j) N r z.2) s -
            (rawBundleConnLap g ((LeviCivita g).alternating m)
                (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
                  (branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1))
                  (fun j => C z.1 a j) N s) z.2 -
              K z.2 (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
                  (branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1))
                  (fun j => C z.1 a j) N s z.2)) =
            (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1)
                z.2 / (2 * s))) * s ^ N) •
              (rawBundleConnLap g ((LeviCivita g).alternating m) (C z.1 a N) z.2 -
                K z.2 (C z.1 a N z.2)))
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N rate : ℕ) (hN : rate + 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ),
      (∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating m)
              (fun x' => G s x' y b) x - K x (G s x y b))) s) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer m (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer m (R s) x y‖ ≤ A * s ^ (rate + 2)) ∧
      (∀ (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M m),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer m (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer m (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer m (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ)) ∧
      (∀ c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (y x : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin m]→L[ℝ] ℝ),
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
          c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x))
        Real.sqrt (metricExteriorInnerAt g x ((Λ₀^[2]) (fun x' => R s x' y (W.ρ m y β)) x)
          ((Λ₀^[2]) (fun x' => R s x' y (W.ρ m y β)) x)) ≤ A * s ^ rate * ‖β‖) := by
  classical
  let n : ℝ := Module.finrank ℝ E
  choose D hD hcD hDB C hC hcent hR using hpkg
  have hloc := fun c : M => exists_local_gaussianColumn_parametrix_P2P4Deg_rate g hEnorm
    (standardDiagonalInverseBranch g hEnorm c) ((hD c).inter hO) ⟨hcD c, hOdiag c⟩
    (fun z hz => hDB c hz.1) K (C c) (fun j => (hC c j).mono (fun z hz => hz.1)) N
    (fun z hz a s hs => hR c z hz.1 a N s hs) rate hN hd
  choose U hU hcU hUc hdiag χ hχ hχc hχ1 hχO V e hV hUV hUch hrχ he hβ hP3 hiter hrest using hloc
  -- a finite cover and a subordinate partition of unity in the centre
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hcU x⟩)
  have hcov : (univ : Set M) ⊆ ⋃ i : t, U i := by
    intro x _
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨c, hct⟩, hxc⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    (fun i : t => U i) (fun i => hU i) hcov
  have hφU : ∀ (i : t) (y : M), φ i y ≠ 0 → y ∈ closure (U i) := fun i y hy =>
    subset_closure (hφ i (subset_tsupport _ hy))
  have hφ1 : ∀ y : M, ∑ i : t, φ i y = 1 := fun y => by
    rw [← finsum_eq_sum_of_fintype]; exact φ.sum_eq_one (mem_univ y)
  -- the model basis and the input coordinates
  let ε := Module.finBasis ℝ (E [⋀^Fin m]→L[ℝ] ℝ)
  let crd : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun k => LinearMap.toContinuousLinearMap (ε.coord k)
  let fT : M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ) := fun c y =>
    (trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) c).continuousLinearMapAt ℝ y
  -- columns, their explicit time derivatives and residuals
  let col : M → M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ :=
    fun c y a s => bundleGaussianPolynomial n (e c y) (fun j z => χ c z ^ 2 • C c y a j z) N s
  let dcol : M → M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℝ → ∀ x : M,
      TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ := fun c y a s x =>
    ((4 * Real.pi * s) ^ (-n / 2) * Real.exp (-e c y x / (2 * s))) •
      ((e c y x / (2 * s ^ 2) - n / (2 * s)) •
          (∑ k ∈ Finset.range (N + 1), s ^ k • (χ c x ^ 2 • C c y a k x)) +
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ c x ^ 2 • C c y a k x))
  let res : M → M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℝ → ∀ x : M,
      TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ := fun c y a s x =>
    dcol c y a s x - (rawBundleConnLap g ((LeviCivita g).alternating m) (col c y a s) x -
      K x (col c y a s x))
  -- the glued kernels
  let T : Finset (t × Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) := Finset.univ
  let gsum : (M → M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℝ → ∀ x : M,
      TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) → ℝ → ∀ x : M, M → (E [⋀^Fin m]→L[ℝ] ℝ) →
      TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ := fun F s x y b =>
    ∑ p ∈ T, (φ p.1 y * crd p.2 (fT p.1 y b)) • F p.1 y (ε p.2) s x
  let lin : (M → M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℝ → ∀ x : M,
      TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) → ℝ → M → M →
      (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ) := fun F s x y =>
    LinearMap.toContinuousLinearMap
      { toFun := fun b => gsum F s x y b
        map_add' := fun b b' => by
          simp only [gsum, map_add, mul_add, add_smul]
          exact Finset.sum_add_distrib
        map_smul' := fun c b => by
          simp only [gsum, map_smul, smul_eq_mul, RingHom.id_apply]
          refine (Finset.sum_congr rfl (fun p _ => ?_)).trans (Finset.smul_sum
            (N := TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)).symm
          rw [mul_left_comm, ← smul_smul] }
  let G : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ) := lin col
  let R : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ) := lin res
  have hGapp : ∀ s x y b, @Eq (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (G s x y b)
      (∑ p ∈ T, (φ p.1 y * ((crd p.2).comp (fT p.1 y)) b) • col p.1 y (ε p.2) s x) :=
    fun _ _ _ _ => rfl
  have hRapp : ∀ s x y b, @Eq (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (R s x y b)
      (∑ p ∈ T, (φ p.1 y * ((crd p.2).comp (fT p.1 y)) b) • res p.1 y (ε p.2) s x) :=
    fun _ _ _ _ => rfl
  -- joint smoothness in (time, centre, point)
  have hcolres := fun (i : t) (a : E [⋀^Fin m]→L[ℝ] ℝ) =>
    gp_colRes_contMDiffOn_time g K N (hV i) (he i) (hβ i) a
  have hcols : ∀ (i : t) (y : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s → y ∈ V i →
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun x => (⟨x, col i y a s x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) := by
    intro i y a s hs hy
    have hι : ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) ∞
        (fun x : M => ((s, y), x)) := contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp ((hcolres i a).1.comp hι.contMDiffOn (fun x _ => ⟨hs, hy⟩))
  -- the input coordinate bound
  have hJ : ∀ i : t, ∃ LJ : ℝ, 0 ≤ LJ ∧ ∀ y ∈ tsupport (φ i), ‖W.Jc i y‖ ≤ LJ := by
    intro i
    have hK : IsCompact (tsupport (φ i)) := isCompact_univ.of_isClosed_subset (isClosed_tsupport _)
      (subset_univ _)
    have hsub : tsupport (φ i) ⊆ (chartAt E (i : M)).source :=
      fun y hy => hUch i (subset_closure (hφ i hy))
    obtain ⟨LJ, hLJ⟩ := hK.exists_bound_of_continuousOn ((W.continuousOn_Jc i).mono hsub)
    exact ⟨max LJ 0, le_max_right _ _, fun y hy => (hLJ y hy).trans (le_max_left _ _)⟩
  choose LJ hLJ0 hLJ using hJ
  have hin : ∀ p ∈ T, ∀ (y : M) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin m]→L[ℝ] ℝ),
      φ p.1 y ≠ 0 → |((crd p.2).comp (fT p.1 y)) (W.ρ m y β)| ≤
        (‖crd p.2‖ * LJ p.1 ^ m) * ‖β‖ := by
    intro p _ y β hφy
    have hy : y ∈ (chartAt E (p.1 : M)).source := hUch p.1 (hφU p.1 y hφy)
    have hyt : y ∈ tsupport (φ p.1) := subset_tsupport _ hφy
    change |crd p.2 (fT p.1 y (W.ρ m y β))| ≤ _
    rw [show fT p.1 y (W.ρ m y β) = β.compContinuousLinearMap (W.Jc p.1 y) from
      W.trivializationAt_ρ m p.1 hy β]
    refine (le_of_eq (Real.norm_eq_abs _).symm).trans ?_
    refine ((crd p.2).le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le β (W.Jc p.1 y)).trans ?_
    rw [Fintype.card_fin, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hLJ p.1 y hyt) m) (norm_nonneg _)
  obtain ⟨Cι, hCι, hι⟩ := W.exists_norm_ι_le g m
  have hL0 : ∀ p : t × Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)),
      0 ≤ ‖crd p.2‖ * LJ p.1 ^ m := fun p => by have := hLJ0 p.1; positivity
  have hφ0 : ∀ (p : t × Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) (y : M), 0 ≤ φ p.1 y :=
    fun p y => φ.nonneg _ _
  let Rε : ℝ := ∑ k, ‖ε k‖
  have hεR : ∀ k, ‖ε k‖ ≤ Rε := fun k =>
    Finset.single_le_sum (f := fun k => ‖ε k‖) (fun k _ => norm_nonneg _) (Finset.mem_univ k)
  -- (P1) ingredients
  have hcfc : ∀ p : t × Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)),
      ContinuousOn (fun y => ((crd p.2).comp (fT p.1 y)).comp (W.ρ m y))
        (V p.1 ∩ (chartAt E (p.1 : M)).source) := by
    intro p
    have hJc := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)
      (E := E) (F := EuclideanSpace ℝ (Fin W.n)) (G := ℝ) (ι := Fin m)).comp_continuousOn
        ((W.continuousOn_Jc p.1).mono (Set.inter_subset_right :
          V p.1 ∩ (chartAt E (p.1 : M)).source ⊆ (chartAt E (p.1 : M)).source))
    have hc2 : ContinuousOn (fun y => (crd p.2).comp
        (ContinuousAlternatingMap.compContinuousLinearMapCLM (W.Jc p.1 y)))
        (V p.1 ∩ (chartAt E (p.1 : M)).source) :=
      (continuousOn_const : ContinuousOn (fun _ : M => crd p.2) _).clm_comp hJc
    refine hc2.congr (fun y hy => ?_)
    refine ContinuousLinearMap.ext (fun β => ?_)
    exact congrArg (crd p.2) (W.trivializationAt_ρ m p.1 hy.2 β)
  have hOsub : ∀ p ∈ T, tsupport (fun y => φ (p : t × Fin (Module.finrank ℝ
      (E [⋀^Fin m]→L[ℝ] ℝ))).1 y) ⊆ V p.1 ∩ (chartAt E (p.1 : M)).source := fun p _ y hy =>
    ⟨hUV p.1 (subset_closure (hφ p.1 hy)), hUch p.1 (subset_closure (hφ p.1 hy))⟩
  refine ⟨G, R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- heat equation
    intro s hs y b
    exact gp_heat_of_sum g K T (fun p y => φ p.1 y) (fun p y => (crd p.2).comp (fT p.1 y))
      (fun p s y x => col p.1 y (ε p.2) s x) (fun p s y x => dcol p.1 y (ε p.2) s x) G R
      hGapp hRapp (fun p _ hφy => hcols p.1 y (ε p.2) s hs (hUV p.1 (hφU p.1 y hφy)))
      (fun p _ x => hasDerivAt_bundleGaussianPolynomial n (e p.1 y)
        (fun j z => χ p.1 z ^ 2 • C p.1 y (ε p.2) j z) N x hs) b
  · -- (P2)
    have hP2c' : ∀ i : t, ∃ A : ℝ, 0 ≤ A ∧ ∀ ψ : M → ℝ, Continuous ψ →
        (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) → tsupport ψ ⊆ closure (U i) →
        ∀ (k : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))), ∀ x : M, ∀ s ∈ Ioc (0 : ℝ) 1,
        ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (col i p (ε k) s x) (col i p (ε k) s x))
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A := by
      intro i
      obtain ⟨h2c, -, -⟩ := hrest i
      obtain ⟨A, hA, hAb⟩ := h2c Rε
      exact ⟨A, hA, fun ψ hψc hψ hψU k x s hs => hAb ψ hψc hψ hψU (ε k) (hεR k) x s hs⟩
    choose A2 hA20 hA2 using hP2c'
    have hint : ∀ (i : t) k s x, 0 < s → Integrable (fun y => φ i y *
        Real.sqrt (metricExteriorInnerAt g x (col i y (ε k) s x) (col i y (ε k) s x)))
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) := by
      intro i k s x hs
      let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
      have hj := contMDiffOn_metricExteriorInnerAt_partial (IP := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) g
        (α := fun (w : ℝ × M) x => col i w.2 (ε k) w.1 x)
        (β := fun (w : ℝ × M) x => col i w.2 (ε k) w.1 x) (hcolres i (ε k)).1 (hcolres i (ε k)).1
      have hι' : ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) ∞
          (fun y : M => ((s, y), x)) :=
        (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
      have hcont0 := (hj.comp hι'.contMDiffOn (fun y hy => ⟨hs, hy⟩)).continuousOn
      have hcont : ContinuousOn (fun y => Real.sqrt
          (metricExteriorInnerAt g x (col i y (ε k) s x) (col i y (ε k) s x))) (V i) :=
        Real.continuous_sqrt.comp_continuousOn hcont0
      have hc := continuous_mul_of_continuousOn_of_tsupport_subset (hV i)
        (φ i).contMDiff.continuous hcont (fun y hy => hUV i (subset_closure (hφ i hy)))
      exact hc.integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    refine ⟨∑ p ∈ T, A2 p.1 * ((‖crd p.2‖ * LJ p.1 ^ m) * Cι),
      Finset.sum_nonneg (fun p _ => mul_nonneg (hA20 p.1) (mul_nonneg (hL0 p) hCι)), ?_⟩
    intro s hs x
    have hpt := fun y => gp_norm_transfer_le_sum g W T (fun p y => φ p.1 y)
      (fun p y => (crd p.2).comp (fT p.1 y)) (fun p s y x => col p.1 y (ε p.2) s x) G hGapp
      hCι hι (fun p => ‖crd p.2‖ * LJ p.1 ^ m) hL0 hφ0 hin s x y
    have hBfi : Integrable (fun y => ∑ p ∈ T, (φ p.1 y *
        Real.sqrt (metricExteriorInnerAt g x (col p.1 y (ε p.2) s x) (col p.1 y (ε p.2) s x))) *
          ((‖crd p.2‖ * LJ p.1 ^ m) * Cι))
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) :=
      integrable_finsetSum _ (fun p _ => (hint p.1 p.2 s x hs.1).mul_const _)
    calc ∫ y, ‖W.transfer m (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
        ≤ ∫ y, ∑ p ∈ T, (φ p.1 y *
            Real.sqrt (metricExteriorInnerAt g x (col p.1 y (ε p.2) s x) (col p.1 y (ε p.2) s x))) *
              ((‖crd p.2‖ * LJ p.1 ^ m) * Cι)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall (fun y => by
            simp only [Pi.zero_apply]; exact norm_nonneg (W.transfer m (G s) x y))) hBfi (Filter.Eventually.of_forall hpt)
      _ = ∑ p ∈ T, (∫ y, φ p.1 y * Real.sqrt (metricExteriorInnerAt g x (col p.1 y (ε p.2) s x)
            (col p.1 y (ε p.2) s x)) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) *
              ((‖crd p.2‖ * LJ p.1 ^ m) * Cι) := by
          rw [integral_finsetSum _ (fun p _ => (hint p.1 p.2 s x hs.1).mul_const _)]
          exact Finset.sum_congr rfl (fun p _ => integral_mul_const _ _)
      _ ≤ ∑ p ∈ T, A2 p.1 * ((‖crd p.2‖ * LJ p.1 ^ m) * Cι) := by
          apply Finset.sum_le_sum
          intro p _
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hL0 p) hCι)
          exact hA2 p.1 (φ p.1) (φ p.1).contMDiff.continuous
            (fun q => ⟨φ.nonneg _ _, φ.le_one _ _⟩) (fun q hq => subset_closure (hφ p.1 hq)) p.2 x s hs
  · -- (P3)
    have hP3' : ∀ i : t, ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ closure (U i), ∀ (k : Fin (Module.finrank ℝ
        (E [⋀^Fin m]→L[ℝ] ℝ))), ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        metricExteriorInnerAt g x (res i y (ε k) s x) (res i y (ε k) s x) ≤ A * s ^ (2 * rate + 4) := by
      intro i
      obtain ⟨A, hA, hAb⟩ := hP3 i Rε
      exact ⟨A, hA, fun y hy k s hs x => hAb y hy (ε k) (hεR k) s hs x⟩
    choose A3 hA30 hA3 using hP3'
    refine ⟨∑ p ∈ T, Real.sqrt (A3 p.1) * ((‖crd p.2‖ * LJ p.1 ^ m) * Cι),
      Finset.sum_nonneg (fun p _ => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hL0 p) hCι)), ?_⟩
    intro s hs x y
    have hs0 : 0 ≤ s := hs.1.le
    refine (gp_norm_transfer_le_sum g W T (fun p y => φ p.1 y)
      (fun p y => (crd p.2).comp (fT p.1 y)) (fun p s y x => res p.1 y (ε p.2) s x) R hRapp
      hCι hι (fun p => ‖crd p.2‖ * LJ p.1 ^ m) hL0 hφ0 hin s x y).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    by_cases hφy : φ p.1 y = 0
    · rw [hφy, zero_mul, zero_mul]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hL0 p) hCι)) (by positivity)
    · have hyU := hφU p.1 y hφy
      have h2 : Real.sqrt (metricExteriorInnerAt g x (res p.1 y (ε p.2) s x)
          (res p.1 y (ε p.2) s x)) ≤ Real.sqrt (A3 p.1) * s ^ (rate + 2) := by
        calc _ ≤ Real.sqrt (A3 p.1 * s ^ (2 * rate + 4)) := Real.sqrt_le_sqrt (hA3 p.1 y hyU p.2 s hs x)
          _ = Real.sqrt (A3 p.1) * s ^ (rate + 2) := by
            rw [Real.sqrt_mul (hA30 p.1), show s ^ (2 * rate + 4) = (s ^ (rate + 2)) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
      have h3 : φ p.1 y * Real.sqrt (metricExteriorInnerAt g x (res p.1 y (ε p.2) s x)
          (res p.1 y (ε p.2) s x)) ≤ Real.sqrt (A3 p.1) * s ^ (rate + 2) :=
        (mul_le_of_le_one_left (Real.sqrt_nonneg _) (φ.le_one _ _)).trans h2
      calc φ p.1 y * Real.sqrt (metricExteriorInnerAt g x (res p.1 y (ε p.2) s x)
            (res p.1 y (ε p.2) s x)) * ((‖crd p.2‖ * LJ p.1 ^ m) * Cι)
          ≤ Real.sqrt (A3 p.1) * s ^ (rate + 2) * ((‖crd p.2‖ * LJ p.1 ^ m) * Cι) :=
            mul_le_mul_of_nonneg_right h3 (mul_nonneg (hL0 p) hCι)
        _ = Real.sqrt (A3 p.1) * ((‖crd p.2‖ * LJ p.1 ^ m) * Cι) * s ^ (rate + 2) := by ring
  · -- (P4')
    intro y b h
    have hbase : ∀ i : t, φ i y ≠ 0 → y ∈ (trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) (i : M)).baseSet := fun i hφy =>
      ⟨hUch i (hφU i y hφy), mem_univ y⟩
    have hval0 := gp_centre_sum (fun i : t => (i : M)) (fun i y => φ i y) y b (hφ1 y) hbase
    refine gp_weak_initial_of_sum g T (fun p y => φ p.1 y) (fun p y => (crd p.2).comp (fT p.1 y))
      (fun p s y x => col p.1 y (ε p.2) s x) G hGapp y b h (fun p => C p.1 y (ε p.2) 0 y)
      ?_ ?_ ?_
    · intro p _ ha s hs
      have hφy : φ p.1 y ≠ 0 := fun h0 => ha (by rw [h0, zero_mul])
      let α : DifferentialForm 𝓘(ℝ, E) M m :=
        ⟨fun x => col p.1 y (ε p.2) s x, hcols p.1 y (ε p.2) s hs (hUV p.1 (hφU p.1 y hφy))⟩
      exact (contMDiff_metricExteriorInnerAt g h α).continuous
    · intro p _ ha
      have hφy : φ p.1 y ≠ 0 := fun h0 => ha (by rw [h0, zero_mul])
      obtain ⟨-, -, h4⟩ := hrest p.1
      exact h4 y (hφU p.1 y hφy) (ε p.2) h
    · refine Eq.trans (Finset.sum_congr rfl (fun p _ => ?_)) hval0
      by_cases hφy : φ p.1 y = 0
      · simp only [hφy, zero_mul, zero_smul]
      · exact congrArg₂ (fun (r : ℝ) (v : TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] ℝ) => r • v) rfl
          (hcent p.1 y (hdiag p.1 y (hφU p.1 y hφy)).1 (ε p.2))
  · -- (P1) for `G`
    exact W.continuousOn_transfer_of_sum m T (fun p y => φ p.1 y)
      (fun p _ => (φ p.1).contMDiff.continuous)
      (fun p => V p.1 ∩ (chartAt E (p.1 : M)).source)
      (fun p _ => (hV p.1).inter (chartAt E (p.1 : M)).open_source) hOsub
      (fun p y => (crd p.2).comp (fT p.1 y)) (fun p _ => hcfc p)
      (fun p s y x => col p.1 y (ε p.2) s x)
      (fun p _ => (hcolres p.1 (ε p.2)).1.continuousOn.mono (fun z hz => ⟨hz.1, hz.2.1⟩))
      G hGapp
  · -- (P1) for `R`
    exact W.continuousOn_transfer_of_sum m T (fun p y => φ p.1 y)
      (fun p _ => (φ p.1).contMDiff.continuous)
      (fun p => V p.1 ∩ (chartAt E (p.1 : M)).source)
      (fun p _ => (hV p.1).inter (chartAt E (p.1 : M)).open_source) hOsub
      (fun p y => (crd p.2).comp (fT p.1 y)) (fun p _ => hcfc p)
      (fun p s y x => res p.1 y (ε p.2) s x)
      (fun p _ => (hcolres p.1 (ε p.2)).2.continuousOn.mono (fun z hz => ⟨hz.1, hz.2.1⟩))
      R hRapp
  · -- support near the diagonal
    intro s x y hxy
    have hcol0 : ∀ (p : t × Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))), φ p.1 y ≠ 0 →
        ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ∀ᶠ x' in 𝓝 x, col p.1 y a s x' = 0 := by
      intro p hφy a
      have hyU := hφU p.1 y hφy
      have hx : x ∉ tsupport (χ p.1) := fun hx => hxy (hχO p.1 y hyU x hx).2
      have hev : χ p.1 =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      filter_upwards [hev] with x' hx'
      simp only [Pi.zero_apply] at hx'
      simp only [col, bundleGaussianPolynomial, hx', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_smul, smul_zero, Finset.sum_const_zero]
    refine ⟨ContinuousLinearMap.ext fun b => ?_, ContinuousLinearMap.ext fun b => ?_⟩
    · refine (hGapp s x y b).trans (Finset.sum_eq_zero (fun p _ => ?_))
      by_cases hφy : φ p.1 y = 0
      · rw [hφy, zero_mul, zero_smul]
      · rw [(hcol0 p hφy (ε p.2)).self_of_nhds, smul_zero]
    · refine (hRapp s x y b).trans (Finset.sum_eq_zero (fun p _ => ?_))
      by_cases hφy : φ p.1 y = 0
      · rw [hφy, zero_mul, zero_smul]
      · have hyU := hφU p.1 y hφy
        have hx : x ∉ tsupport (χ p.1) := fun hx => hxy (hχO p.1 y hyU x hx).2
        have hχx : χ p.1 x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hL : rawBundleConnLap g ((LeviCivita g).alternating m) (col p.1 y (ε p.2) s) x = 0 :=
          rawBundleConnLap_eq_zero_of_eventuallyEq_zero g ((LeviCivita g).alternating m)
            (hcol0 p hφy (ε p.2))
        have hc0 : col p.1 y (ε p.2) s x = 0 := (hcol0 p hφy (ε p.2)).self_of_nhds
        have hd0 : dcol p.1 y (ε p.2) s x = 0 := by
          simp only [dcol, hχx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
            smul_zero, Finset.sum_const_zero, add_zero]
        have hres : res p.1 y (ε p.2) s x = 0 := by
          simp only [res, hL, hc0, hd0, map_zero, sub_zero]
        rw [hres, smul_zero]
  · -- (P2) in the point variable
    have hP2x' : ∀ i : t, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure (U i),
        ∀ (k : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))), ∀ s ∈ Ioc (0 : ℝ) 1,
        ∫ x, Real.sqrt (metricExteriorInnerAt g x (col i p (ε k) s x) (col i p (ε k) s x))
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A := by
      intro i
      obtain ⟨-, h2x, -⟩ := hrest i
      obtain ⟨A, hA, hAb⟩ := h2x Rε
      exact ⟨A, hA, fun p hp k s hs => hAb p hp (ε k) (hεR k) s hs⟩
    choose A4 hA40 hA4 using hP2x'
    refine ⟨∑ p ∈ T, A4 p.1 * ((‖crd p.2‖ * LJ p.1 ^ m) * Cι),
      Finset.sum_nonneg (fun p _ => mul_nonneg (hA40 p.1) (mul_nonneg (hL0 p) hCι)), ?_⟩
    intro s hs y
    let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
    have hcontx : ∀ p : t × Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)), φ p.1 y ≠ 0 →
        Continuous (fun x => Real.sqrt (metricExteriorInnerAt g x (col p.1 y (ε p.2) s x)
          (col p.1 y (ε p.2) s x))) := by
      intro p hφy
      let α : DifferentialForm 𝓘(ℝ, E) M m :=
        ⟨fun x => col p.1 y (ε p.2) s x, hcols p.1 y (ε p.2) s hs.1 (hUV p.1 (hφU p.1 y hφy))⟩
      exact Real.continuous_sqrt.comp (contMDiff_metricExteriorInnerAt g α α).continuous
    have hintx : ∀ p : t × Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)), Integrable
        (fun x => (φ p.1 y * Real.sqrt (metricExteriorInnerAt g x (col p.1 y (ε p.2) s x)
          (col p.1 y (ε p.2) s x))) * ((‖crd p.2‖ * LJ p.1 ^ m) * Cι))
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) := by
      intro p
      by_cases hφy : φ p.1 y = 0
      · simp only [hφy, zero_mul]
        exact integrable_zero _ _ _
      · exact (((continuous_const.mul (hcontx p hφy)).mul continuous_const).integrable_of_hasCompactSupport
          (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)))
    have hpt := fun x => gp_norm_transfer_le_sum g W T (fun p y => φ p.1 y)
      (fun p y => (crd p.2).comp (fT p.1 y)) (fun p s y x => col p.1 y (ε p.2) s x) G hGapp
      hCι hι (fun p => ‖crd p.2‖ * LJ p.1 ^ m) hL0 hφ0 hin s x y
    calc ∫ x, ‖W.transfer m (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
        ≤ ∫ x, ∑ p ∈ T, (φ p.1 y *
            Real.sqrt (metricExteriorInnerAt g x (col p.1 y (ε p.2) s x) (col p.1 y (ε p.2) s x))) *
              ((‖crd p.2‖ * LJ p.1 ^ m) * Cι)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => by
            simp only [Pi.zero_apply]; exact norm_nonneg (W.transfer m (G s) x y)))
            (integrable_finsetSum _ (fun p _ => hintx p)) (Filter.Eventually.of_forall hpt)
      _ = ∑ p ∈ T, (φ p.1 y * ∫ x, Real.sqrt (metricExteriorInnerAt g x (col p.1 y (ε p.2) s x)
            (col p.1 y (ε p.2) s x)) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) *
              ((‖crd p.2‖ * LJ p.1 ^ m) * Cι) := by
          rw [integral_finsetSum _ (fun p _ => hintx p)]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [integral_mul_const, integral_const_mul]
      _ ≤ ∑ p ∈ T, A4 p.1 * ((‖crd p.2‖ * LJ p.1 ^ m) * Cι) := by
          apply Finset.sum_le_sum
          intro p _
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hL0 p) hCι)
          by_cases hφy : φ p.1 y = 0
          · rw [hφy, zero_mul]; exact hA40 p.1
          · exact (mul_le_of_le_one_left (integral_nonneg (fun x => Real.sqrt_nonneg _))
              (φ.le_one _ _)).trans (hA4 p.1 y (hφU p.1 y hφy) p.2 s hs)
  · -- joint smoothness of the columns
    intro y b
    have hι : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) ∞
        (fun z : ℝ × M => ((z.1, y), z.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact ⟨gp_joint_of_sum T (fun p y => φ p.1 y) (fun p y => (crd p.2).comp (fT p.1 y))
        (fun p s y x => col p.1 y (ε p.2) s x) G hGapp y b (fun p _ hφy =>
          (hcolres p.1 (ε p.2)).1.comp hι.contMDiffOn
            (fun z hz => ⟨hz.1, hUV p.1 (hφU p.1 y hφy)⟩)),
      gp_joint_of_sum T (fun p y => φ p.1 y) (fun p y => (crd p.2).comp (fT p.1 y))
        (fun p s y x => res p.1 y (ε p.2) s x) R hRapp y b (fun p _ hφy =>
          (hcolres p.1 (ε p.2)).2.comp hι.contMDiffOn
            (fun z hz => ⟨hz.1, hUV p.1 (hφU p.1 y hφy)⟩))⟩
  · -- (P3, iterate)
    intro c₁
    have hI' : ∀ i : t, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure (U i),
        ∀ (k : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))), ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
          c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x))
        metricExteriorInnerAt g q ((Λ₀^[2]) (res i p (ε k) s) q)
          ((Λ₀^[2]) (res i p (ε k) s) q) ≤ A * s ^ (2 * rate) := by
      intro i
      obtain ⟨A, hA, hAb⟩ := hiter i Rε c₁
      exact ⟨A, hA, fun p hp k s hs q => hAb p hp (ε k) (hεR k) s hs q⟩
    choose A5 hA50 hA5 using hI'
    refine ⟨∑ p ∈ T, Real.sqrt (A5 p.1) * (‖crd p.2‖ * LJ p.1 ^ m),
      Finset.sum_nonneg (fun p _ => mul_nonneg (Real.sqrt_nonneg _) (hL0 p)), ?_⟩
    intro s hs y x β
    have hι : ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) ∞
        (fun x' : M => ((s, y), x')) := contMDiff_const.prodMk contMDiff_id
    have hbound := gp_iterate_of_sum g K W c₁ T (fun p y => φ p.1 y)
      (fun p y => (crd p.2).comp (fT p.1 y)) (fun p s y x => res p.1 y (ε p.2) s x) R hRapp
      (fun p => ‖crd p.2‖ * LJ p.1 ^ m) (fun p => A5 p.1 * s ^ (2 * rate)) hL0 hφ0
      (fun p y => φ.le_one _ _) hin s y x β
      (fun p _ hφy => contMDiffOn_univ.mp ((hcolres p.1 (ε p.2)).2.comp hι.contMDiffOn
        (fun x' _ => ⟨hs.1, hUV p.1 (hφU p.1 y hφy)⟩)))
      (fun p _ hφy => hA5 p.1 y (hφU p.1 y hφy) p.2 s hs x)

    calc _ ≤ (∑ p ∈ T, Real.sqrt (A5 p.1 * s ^ (2 * rate)) *
          (‖crd p.2‖ * LJ p.1 ^ m)) * ‖β‖ := hbound
      _ = (∑ p ∈ T, Real.sqrt (A5 p.1) * (‖crd p.2‖ * LJ p.1 ^ m)) *
          s ^ rate * ‖β‖ := by
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Real.sqrt_mul (hA50 p.1), show s ^ (2 * rate) = (s ^ rate) ^ 2 by ring,
          Real.sqrt_sq (pow_nonneg hs.1.le _)]
        ring


/-- The order-zero specialization of the uniform-rate parametrix construction. -/
theorem exists_global_gaussianParametrixDeg
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g) (W : Whitney.Data E M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    (hpkg : ∀ c : M, ∃ D : Set (M × M), IsOpen D ∧ (c, c) ∈ D ∧
      D ⊆ (standardDiagonalInverseBranch g hEnorm c).dom ∧
      ∃ C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ,
        (∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
          (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
              (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)))
          {z | (z.1.1, z.2) ∈ D}) ∧
        (∀ p : M, (p, p) ∈ D → ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, C p a 0 p =
          (trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun p : M => TangentSpace 𝓘(ℝ, E) p [⋀^Fin m]→L[ℝ] ℝ) c).symmL ℝ p a) ∧
        ∀ z ∈ D, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
          deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
              (branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1))
              (fun j => C z.1 a j) N r z.2) s -
            (rawBundleConnLap g ((LeviCivita g).alternating m)
                (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
                  (branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1))
                  (fun j => C z.1 a j) N s) z.2 -
              K z.2 (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
                  (branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1))
                  (fun j => C z.1 a j) N s z.2)) =
            (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1)
                z.2 / (2 * s))) * s ^ N) •
              (rawBundleConnLap g ((LeviCivita g).alternating m) (C z.1 a N) z.2 -
                K z.2 (C z.1 a N z.2)))
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N : ℕ) (hN : 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ),
      (∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating m)
              (fun x' => G s x' y b) x - K x (G s x y b))) s) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        ∫ y, ‖W.transfer m (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer m (R s) x y‖ ≤ A * s ^ 2) ∧
      (∀ (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M m),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer m (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer m (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer m (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ)) ∧
      (∀ c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (y x : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin m]→L[ℝ] ℝ),
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
          c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x))
        Real.sqrt (metricExteriorInnerAt g x ((Λ₀^[2]) (fun x' => R s x' y (W.ρ m y β)) x)
          ((Λ₀^[2]) (fun x' => R s x' y (W.ρ m y β)) x)) ≤ A * ‖β‖) := by
  simpa only [Nat.zero_add, pow_zero, mul_one] using
    exists_global_gaussianParametrixDeg_rate g hEnorm W K hpkg O hO hOdiag N 0 hN hd

end GlobalParametrixDeg

end IndexTheory
