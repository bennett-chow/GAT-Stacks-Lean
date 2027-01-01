import IndexTheory.Index.SpinorFirstJetH2Image4

/-! Ordered third derivatives of first-jet images, with fixed smooth compact
coefficients. The commutator uses at most fourth input jets and fourth
coefficient jets; no fifth input jet or desired estimate is a hypothesis. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.FirstJetH3Estimate
open MeasureTheory Filter Set
open FirstOrderGraphMollification FirstOrderSmoothCommutator FirstOrderJetEstimate
open ThirdMatrixProduct (directional orderedJets)
open scoped ContDiff Topology
variable {n : ℕ} {V W ι : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem directional_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} (hu : ContDiff ℝ ∞ u) (v : E) : ContDiff ℝ ∞ (directional v u) :=
  (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem directional_sub {u z : E → W} (hu : ContDiff ℝ ∞ u)
    (hz : ContDiff ℝ ∞ z) (v : E) :
    directional v (u - z) = directional v u - directional v z := by
  funext x
  exact congrArg (fun A : E →L[ℝ] W => A v)
    (fderiv_sub (hu.differentiable (by simp) x) (hz.differentiable (by simp) x))

private theorem directional_sum {f : ι → E → W} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (v : E) :
    directional v (fun x => ∑ j, f j x) = fun x => ∑ j, directional v (f j) x := by
  funext x
  simp only [directional, fderiv_fun_sum (u := Finset.univ)
    (fun j _ => (hf j).differentiable (by simp) x), sum_apply]


private theorem third_sub {u z : E → W} (hu : ContDiff ℝ ∞ u)
    (hz : ContDiff ℝ ∞ z) (w z' t : E) :
    directional t (directional z' (directional w (u - z))) =
      directional t (directional z' (directional w u)) -
        directional t (directional z' (directional w z)) := by
  rw [directional_sub hu hz,
    directional_sub (directional_smooth hu w) (directional_smooth hz w),
    directional_sub (directional_smooth (directional_smooth hu w) z')
      (directional_smooth (directional_smooth hz w) z')]

private theorem third_sum {f : ι → E → W} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (w z t : E) :
    directional t (directional z (directional w (fun x => ∑ j, f j x))) =
      fun x => ∑ j, directional t (directional z (directional w (f j))) x := by
  rw [directional_sum hf, directional_sum (fun j => directional_smooth (hf j) w),
    directional_sum (fun j => directional_smooth (directional_smooth (hf j) w) z)]

private theorem third_firstJet_expression
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ContDiff ℝ ∞ b)
    {u : E → V} (hu : ContDiff ℝ ∞ u) (r w z t : E) :
    directional t (directional z (directional w (firstOrder a b v (directional r u)))) =
      fun x => directional t (directional z (directional w (directional r (firstOrder a b v u)))) x -
        (∑ j, directional t (directional z (directional w
          (fun y => directional r (a j) y (directional (v j) u y)))) x) -
        directional t (directional z (directional w (fun y => directional r b y (u y)))) x := by
  have hprod (j : ι) : ContDiff ℝ ∞
      (fun y => directional r (a j) y (directional (v j) u y)) :=
    (directional_smooth (ha j) r).clm_apply (directional_smooth hu (v j))
  have hsum : ContDiff ℝ ∞ (fun y => ∑ j, directional r (a j) y (directional (v j) u y)) :=
    ContDiff.sum fun j _ => hprod j
  have hbp : ContDiff ℝ ∞ (fun y => directional r b y (u y)) :=
    (directional_smooth hb r).clm_apply hu
  have hPu := directional_smooth (contDiff_firstOrder a b v ha hb hu) r
  have he : firstOrder a b v (directional r u) =
      (directional r (firstOrder a b v u) -
        fun y => ∑ j, directional r (a j) y (directional (v j) u y)) -
        fun y => directional r b y (u y) := by
    funext y
    exact firstOrder_derivative a b v (fun j => (ha j).differentiable (by simp) y)
      (hb.differentiable (by simp) y) hu.contDiffAt r
  have hdiff : ContDiff ℝ ∞ (directional r (firstOrder a b v u) -
      fun y => ∑ j, directional r (a j) y (directional (v j) u y)) := hPu.sub hsum
  rw [he, third_sub hdiff hbp, third_sub hPu hsum, third_sum hprod]
  rfl

/-- One coefficient-dependent constant controls the actual ordered third
first-jet image, before any smooth compact input is selected. Every L2
membership is derived from the actual functions. -/
theorem exists_firstJet_image_thirdDerivative_bound
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E) (r w z t : E)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : E → V, ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (directional t (directional z (directional w
        (firstOrder a b v (directional r u))))) 2 volume).toReal ≤
      B * ((eLpNorm (directional t (directional z (directional w
          (directional r (firstOrder a b v u))))) 2 volume).toReal +
        ∑ i : Fin 8, (eLpNorm (orderedJets w z t u i) 2 volume).toReal +
        ∑ j, ∑ i : Fin 8,
          (eLpNorm (orderedJets w z t (directional (v j) u) i) 2 volume).toReal) := by
  classical
  have hda (j : ι) := directional_smooth (ha j) r
  have hdb := directional_smooth hb r
  choose K hK hk using fun j => ThirdMatrixProduct.exists_thirdJet_bound
    (directional r (a j)) (hda j) ((hac j).fderiv_apply ℝ r) w z t
  obtain ⟨K₀,hK₀,hk₀⟩ := ThirdMatrixProduct.exists_thirdJet_bound
    (directional r b) hdb (hbc.fderiv_apply ℝ r) w z t
  let B := 1 + K₀ + ∑ j, K j
  have hsumK : 0 ≤ ∑ j, K j := Finset.sum_nonneg fun j _ => hK j
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hKb : K₀ ≤ B := by dsimp only [B]; linarith
  have hKa (j : ι) : K j ≤ B := by
    have hh := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hK k) (Finset.mem_univ j)
    dsimp only [B]
    linarith
  have haB (j : ι) (x : E) (i : Fin 8) := (hk j x i).trans (hKa j)
  have hbB (x : E) (i : Fin 8) := (hk₀ x i).trans hKb
  refine ⟨B,hB,?_⟩
  intro u hu huc
  have hPu := contDiff_firstOrder a b v ha hb hu
  have hPuc : HasCompactSupport (firstOrder a b v u) :=
    huc.of_isClosed_subset (isClosed_tsupport _) (SupportedMollification.tsupport_firstOrder_subset a b v u)
  have hmain : MemLp (directional t (directional z (directional w
      (directional r (firstOrder a b v u))))) 2 volume :=
    ThirdMatrixProduct.orderedJets_memLp (directional_smooth hPu r)
      (hPuc.fderiv_apply ℝ r) w z t 7
  have hPduc : HasCompactSupport (firstOrder a b v (directional r u)) :=
    (huc.fderiv_apply ℝ r).of_isClosed_subset (isClosed_tsupport _)
      (SupportedMollification.tsupport_firstOrder_subset a b v _)
  have hout : MemLp (directional t (directional z (directional w
      (firstOrder a b v (directional r u))))) 2 volume :=
    ThirdMatrixProduct.orderedJets_memLp (contDiff_firstOrder a b v ha hb (directional_smooth hu r))
      hPduc w z t 7
  let f : Option ι × Fin 8 → E → ℝ := fun i => match i.1 with
    | none => fun x => ‖orderedJets w z t u i.2 x‖
    | some j => fun x => ‖orderedJets w z t (directional (v j) u) i.2 x‖
  have hfm (i : Option ι × Fin 8) : MemLp (f i) 2 volume := by
    rcases i with ⟨j,i⟩
    cases j with
    | none => exact (ThirdMatrixProduct.orderedJets_memLp hu huc w z t i).norm
    | some j => exact (ThirdMatrixProduct.orderedJets_memLp (directional_smooth hu (v j))
        (huc.fderiv_apply ℝ (v j)) w z t i).norm
  have hpoint (x : E) :
      ‖directional t (directional z (directional w (firstOrder a b v (directional r u)))) x‖ ≤
        B * (‖‖directional t (directional z (directional w
          (directional r (firstOrder a b v u)))) x‖‖ + ∑ i, ‖f i x‖) := by
    rw [third_firstJet_expression a b v ha hb hu r w z t]
    have hj (j : ι) := ThirdMatrixProduct.norm_third_product_le
      (hda j) (directional_smooth hu (v j)) w z t (haB j) x
    have hjb := ThirdMatrixProduct.norm_third_product_le hdb hu w z t hbB x
    have hjs := (norm_sum_le (s := Finset.univ) (fun j =>
      directional t (directional z (directional w
        (fun y => directional r (a j) y (directional (v j) u y)))) x)).trans
        (Finset.sum_le_sum fun j _ => hj j)
    rw [← Finset.mul_sum] at hjs
    have hm := mul_le_mul_of_nonneg_right hB1
      (norm_nonneg (directional t (directional z (directional w
        (directional r (firstOrder a b v u)))) x))
    rw [one_mul] at hm
    have hnorm := (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hm hjs)) hjb)
    apply hnorm.trans_eq
    simp only [f, Fintype.sum_prod_type, Fintype.sum_option, norm_norm]
    ring
  have hh := Spin4.DiracChartEstimate4.toReal_eLpNorm_le_of_norm_le_add_sum
    hB hout.aestronglyMeasurable hmain.norm hfm hpoint
  simp only [f, Fintype.sum_prod_type, Fintype.sum_option] at hh
  rw [eLpNorm_norm _ hmain.aestronglyMeasurable] at hh
  simp_rw [eLpNorm_norm _ (ThirdMatrixProduct.orderedJets_memLp hu huc w z t _).aestronglyMeasurable,
    eLpNorm_norm _ (ThirdMatrixProduct.orderedJets_memLp (directional_smooth hu (v _))
      (huc.fderiv_apply ℝ (v _)) w z t _).aestronglyMeasurable] at hh
  convert hh using 1
  ring

end IndexTheory.Index.FirstJetH3Estimate
