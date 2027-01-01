import IndexTheory.Index.MetricComplexCotangent

/-!
# Real conjugation on the actual metric cotangent L2 completion

This uses the same complex completion and its inherited real norm. The fixed
real space is a closed real subspace; its smooth density is proved by projecting
the same original complex smooth approximation sequence.
-/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.MetricCotangentL2Real
open MetricComplexCotangent Spin4

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)

/-- Smooth conjugation is additive on the original constructed bundle sections. -/
theorem conjugateSection_add (s t : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    Q.conjugateSection (s+t) = Q.conjugateSection s + Q.conjugateSection t := by
  apply ContMDiffSection.ext
  intro x
  apply PiLp.ext
  intro r
  rw [Q.conjugateSection_apply]
  change star ((s x : C4).ofLp r + (t x : C4).ofLp r) =
    (Q.conjugateSection s x : C4).ofLp r + (Q.conjugateSection t x : C4).ofLp r
  exact (star_add _ _).trans (congrArg₂ (· + ·)
    (Q.conjugateSection_apply s x r).symm (Q.conjugateSection_apply t x r).symm)

/-- Conjugation is real-linear, retaining the existing pointwise scalar action. -/
theorem conjugateSection_real_smul (a : ℝ)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    Q.conjugateSection (a • s) = a • Q.conjugateSection s := by
  apply ContMDiffSection.ext
  intro x
  apply PiLp.ext
  intro r
  rw [Q.conjugateSection_apply]
  change star (a • (s x : C4).ofLp r) = a • (Q.conjugateSection s x : C4).ofLp r
  rw [Q.conjugateSection_apply]
  simp [Complex.real_smul]

/-- Complex conjugation is genuinely antilinear on original smooth sections. -/
theorem conjugateSection_complex_smul (a : ℂ)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    Q.conjugateSection (a • s) = star a • Q.conjugateSection s := by
  apply ContMDiffSection.ext
  intro x
  apply PiLp.ext
  intro r
  rw [Q.conjugateSection_apply]
  change star (a * (s x : C4).ofLp r) = star a * (Q.conjugateSection s x : C4).ofLp r
  exact (star_mul' _ _).trans
    (congrArg (star a * ·) (Q.conjugateSection_apply s x r).symm)

/-- The same real projection is literal real-part extraction on actual fibers. -/
theorem fromReal_realPart_apply (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber)
    (x : M) (r : Fin 4) :
    (Q.fromRealForm (Q.realPartForm s) x : C4).ofLp r = (((s x : C4).ofLp r).re : ℂ) := by
  have h := congrArg (fun z : C4 => z r) ((Q.fiberEquiv x).apply_symm_apply (s x))
  change (((Q.fiberEquiv x).symm (s x)
    (((Q.coframe (Q.indexAt x) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single r 1))).re : ℂ) = (((s x : C4).ofLp r).re : ℂ)
  exact congrArg (fun z : ℂ => (z.re : ℂ)) h

/-- Original real-part extraction equals the intrinsic real average. -/
theorem fromReal_realPart_eq_average (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    Q.fromRealForm (Q.realPartForm s) = (1/2 : ℝ) • (s + Q.conjugateSection s) := by
  apply ContMDiffSection.ext
  intro x
  apply PiLp.ext
  intro r
  rw [fromReal_realPart_apply]
  change (((s x : C4).ofLp r).re : ℂ) = (1/2 : ℝ) •
    ((s x : C4).ofLp r + (Q.conjugateSection s x : C4).ofLp r)
  rw [Q.conjugateSection_apply]
  apply Complex.ext <;> simp [Complex.real_smul]
  ring

section Compact
variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev SL := HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
  I (riemannianVolumeMeasure I M g)

private def embed : SL Q →ₗᵢ[ℂ] Q.L2Space :=
  HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g)

private theorem smooth_norm_sq (s : SL Q) :
    ‖s‖^2 = ∫ x, ‖HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s x‖^2
      ∂riemannianVolumeMeasure I M g := by
  have h := HermitianSectionL2.norm_smoothEmbedding_sq I (riemannianVolumeMeasure I M g) s
  change ‖embed Q s‖^2 = _ at h
  rw [(embed Q).norm_map] at h
  exact h

/-- Conjugation retains the ORIGINAL smooth L2 norm tag. -/
def smoothConjugate (s : HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
    I (riemannianVolumeMeasure I M g)) :
    HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g) := Q.conjugateSection s

/-- Actual smooth conjugation preserves the integrated metric norm. -/
theorem conjugateSection_l2_norm (s : SL Q) :
    ‖smoothConjugate Q s‖ = ‖s‖ := by
  have h : ‖smoothConjugate Q s‖^2 = ‖s‖^2 := by
    rw [smooth_norm_sq,smooth_norm_sq]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => congrArg (fun t : ℝ => t^2)
      (Q.conjugateSection_norm s x))
  nlinarith [norm_nonneg (smoothConjugate Q s),norm_nonneg s]

/-- A real-linear isometry on the ORIGINAL smooth L2-normed carrier. -/
def smoothConjugation : SL Q →ₗᵢ[ℝ] SL Q where
  toFun := smoothConjugate Q
  map_add' := conjugateSection_add Q
  map_smul' := conjugateSection_real_smul Q
  norm_map' := conjugateSection_l2_norm Q

/-- Actual completed conjugation, obtained by extending the original isometry. -/
def conjugation : Q.L2Space →ₗᵢ[ℝ] Q.L2Space := (smoothConjugation Q).completion

/-- Completion agrees exactly with original smooth conjugation. -/
theorem conjugation_smooth (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    conjugation Q (HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g) s) =
      HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g)
        (Q.conjugateSection s) :=
  LinearIsometry.completion_apply_coe (smoothConjugation Q) s

/-- Involution extends by the density of the same original smooth sections. -/
theorem conjugation_involutive : Function.Involutive (conjugation Q) := by
  intro u
  apply isClosed_property
    (HermitianSectionL2.denseRange_smoothEmbedding (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g))
    (isClosed_eq ((conjugation Q).continuous.comp (conjugation Q).continuous) continuous_id)
  intro s
  dsimp only [Function.comp_apply,id_eq]
  exact (congrArg (conjugation Q) (conjugation_smooth Q s)).trans
    ((conjugation_smooth Q (Q.conjugateSection s)).trans
      (congrArg (embed Q) (Q.conjugateSection_involutive s)))

/-- Antilinearity extends to the SAME completed complex scalar action. -/
theorem conjugation_complex_smul (a : ℂ) (u : Q.L2Space) :
    conjugation Q (a • u) = star a • conjugation Q u := by
  apply isClosed_property
    (HermitianSectionL2.denseRange_smoothEmbedding (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g))
    (isClosed_eq
      (show Continuous (fun v : Q.L2Space => conjugation Q (a • v)) from
        (conjugation Q).continuous.comp (continuous_id.const_smul a))
      (show Continuous (fun v : Q.L2Space => star a • conjugation Q v) from
        (conjugation Q).continuous.const_smul (star a)))
  intro s
  have he : conjugation Q (a • embed Q s) = embed Q (Q.conjugateSection (a • s)) :=
    (congrArg (conjugation Q) ((embed Q).map_smul a s).symm).trans
      (conjugation_smooth Q (a • s))
  exact he.trans ((congrArg (embed Q) (conjugateSection_complex_smul Q a s)).trans
    (((embed Q).map_smul (star a) (Q.conjugateSection s)).trans
      (congrArg (star a • ·) (conjugation_smooth Q s).symm)))

/-- The fixed-real part of the SAME complex Hilbert completion. -/
def realSubspace : Submodule ℝ Q.L2Space :=
  LinearMap.ker ((conjugation Q).toLinearMap - LinearMap.id)

theorem mem_realSubspace (u : Q.L2Space) : u ∈ realSubspace Q ↔ conjugation Q u = u := by
  change conjugation Q u - u = 0 ↔ conjugation Q u = u
  exact sub_eq_zero

theorem isClosed_realSubspace : IsClosed (realSubspace Q : Set Q.L2Space) := by
  have h : (realSubspace Q : Set Q.L2Space) = {u | conjugation Q u = u} := by
    ext u
    exact mem_realSubspace Q u
  rw [h]
  exact isClosed_eq (conjugation Q).continuous continuous_id

instance realSubspaceCompleteSpace : CompleteSpace (realSubspace Q) :=
  (isClosed_realSubspace Q).completeSpace_coe

/-- The real inner product is the real part of the SAME complex Hermitian pairing;
the norm and topology remain the inherited subspace norm and topology. -/
instance realSubspaceInnerProductSpace : InnerProductSpace ℝ (realSubspace Q) := by
  letI : InnerProductSpace ℝ Q.L2Space := InnerProductSpace.rclikeToReal ℂ Q.L2Space
  exact Submodule.innerProductSpace (realSubspace Q)

theorem realSubspace_inner (u v : realSubspace Q) :
    inner ℝ u v = (inner ℂ u.1 v.1).re := rfl

/-- Actual bounded projection onto real cotangent coefficients. -/
def realProjection : Q.L2Space →L[ℝ] Q.L2Space :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ Q.L2Space +
    (conjugation Q).toContinuousLinearMap)

theorem realProjection_apply (u : Q.L2Space) :
    realProjection Q u = (1/2 : ℝ) • (u + conjugation Q u) := rfl

theorem conjugation_realProjection (u : Q.L2Space) :
    conjugation Q (realProjection Q u) = realProjection Q u := by
  rw [realProjection_apply,map_smul,map_add,conjugation_involutive]
  rw [add_comm]

theorem realProjection_eq_self (u : Q.L2Space) (hu : conjugation Q u = u) :
    realProjection Q u = u := by
  rw [realProjection_apply,hu,← two_smul ℝ u,smul_smul]
  norm_num

theorem realProjection_idempotent : ∀ u, realProjection Q (realProjection Q u) = realProjection Q u := by
  intro u
  exact realProjection_eq_self Q _ (conjugation_realProjection Q u)

theorem realProjection_norm_le (u : Q.L2Space) : ‖realProjection Q u‖ ≤ ‖u‖ := by
  calc
    ‖realProjection Q u‖ = (1/2 : ℝ) * ‖u+conjugation Q u‖ := by
      rw [realProjection_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    _ ≤ (1/2:ℝ) * (‖u‖+‖conjugation Q u‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖u‖ := by rw [(conjugation Q).norm_map]; ring

/-- The same bounded projection, with its actual fixed-real codomain. -/
def realProjectionToSubspace : Q.L2Space →L[ℝ] realSubspace Q :=
  (realProjection Q).codRestrict (realSubspace Q)
    (fun u => (mem_realSubspace Q _).mpr (conjugation_realProjection Q u))

/-- The completed projection agrees with the ORIGINAL real-part form. -/
theorem realProjection_smooth (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    realProjection Q (HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g) s) =
      Q.realL2 (Q.realPartForm s) := by
  have hr (a : ℝ) (t : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
      embed Q (a • t) = a • embed Q t := by
    have he : a • t = (a : ℂ) • t := by
      apply ContMDiffSection.ext
      intro x
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) a (t x)
    exact (congrArg (embed Q) he).trans
      (((embed Q).map_smul (a : ℂ) t).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) a (embed Q t)).symm)
  change realProjection Q (embed Q s) = embed Q (Q.fromRealForm (Q.realPartForm s))
  calc
    realProjection Q (embed Q s) = (1/2 : ℝ) • (embed Q s + embed Q (Q.conjugateSection s)) :=
      congrArg (fun v => (1/2 : ℝ) • (embed Q s + v)) (conjugation_smooth Q s)
    _ = embed Q ((1/2 : ℝ) • (s + Q.conjugateSection s)) :=
      ((hr (1/2) (s+Q.conjugateSection s)).trans
        (congrArg ((1/2 : ℝ) • ·) ((embed Q).map_add s (Q.conjugateSection s)))).symm
    _ = embed Q (Q.fromRealForm (Q.realPartForm s)) :=
      congrArg (embed Q) (fromReal_realPart_eq_average Q s).symm

/-- Every literal original real form belongs to the fixed real L2 subspace. -/
theorem realL2_mem (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    Q.realL2 β ∈ realSubspace Q := by
  apply (mem_realSubspace Q _).mpr
  change conjugation Q (HermitianSectionL2.smoothEmbedding I
    (riemannianVolumeMeasure I M g) (Q.fromRealForm β)) = _
  exact (conjugation_smooth Q (Q.fromRealForm β)).trans
    (congrArg (embed Q) ((Q.realSmoothEquiv β).property))

/-- The literal original smooth real forms enter the inherited real Hilbert subspace. -/
def realSmoothEmbedding : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    realSubspace Q where
  toFun β := ⟨Q.realL2 β,realL2_mem Q β⟩
  map_add' := by
    intro β γ
    apply Subtype.ext
    change embed Q (Q.fromRealForm (β+γ)) = embed Q (Q.fromRealForm β) + embed Q (Q.fromRealForm γ)
    rw [Q.fromRealForm_add]
    exact (embed Q).map_add _ _
  map_smul' := by
    intro a β
    apply Subtype.ext
    change embed Q (Q.fromRealForm (a • β)) = a • embed Q (Q.fromRealForm β)
    rw [Q.fromRealForm_real_smul]
    exact ((embed Q).restrictScalars ℝ).map_smul a (Q.fromRealForm β)

theorem realSmoothEmbedding_injective : Function.Injective (realSmoothEmbedding Q) := by
  intro β γ h
  exact Q.realL2_injective (congrArg Subtype.val h)

/-- One original complex smooth approximation sequence simultaneously yields
an original real smooth approximation, by the proved bounded projection. -/
theorem exists_original_projected_sequence (u : Q.L2Space) (hu : conjugation Q u = u) :
    ∃ s : ℕ → ContMDiffSection I C4 ∞ Q.complexCore.Fiber,
      Tendsto (fun n => HermitianSectionL2.smoothEmbedding I
        (riemannianVolumeMeasure I M g) (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => Q.realL2 (Q.realPartForm (s n))) atTop (𝓝 u) := by
  have hd := HermitianSectionL2.denseRange_smoothEmbedding
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (hd u)
  choose s hs using hv
  have ht' : Tendsto (fun n => embed Q (s n)) atTop (𝓝 u) := by
    have he : (fun n => embed Q (s n)) = v := funext hs
    exact he.symm ▸ ht
  refine ⟨s,ht',?_⟩
  have hp := ((realProjection Q).continuous.tendsto u).comp ht'
  have he : (fun n => realProjection Q (embed Q (s n))) =
      (fun n => Q.realL2 (Q.realPartForm (s n))) :=
    funext (fun n => realProjection_smooth Q (s n))
  rw [Function.comp_def,he,realProjection_eq_self Q u hu] at hp
  exact hp

/-- Density in the actual fixed-real Hilbert subspace is produced, not assumed. -/
theorem denseRange_realSmoothEmbedding : DenseRange (realSmoothEmbedding Q) := by
  intro u
  obtain ⟨s,_,hs⟩ := exists_original_projected_sequence Q u.1 ((mem_realSubspace Q u.1).mp u.2)
  have ht : Tendsto (fun n => realSmoothEmbedding Q (Q.realPartForm (s n))) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr hs
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Set.mem_range_self _)

/-- The inherited real norm is exactly the original metric integral. -/
theorem realSmoothEmbedding_norm_sq
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    ‖realSmoothEmbedding Q β‖^2 =
      ∫ x, β x (metricCovectorSharp g x (β x)) ∂riemannianVolumeMeasure I M g :=
  Q.realL2_norm_sq β

end Compact
end IndexTheory.Index.MetricCotangentL2Real
