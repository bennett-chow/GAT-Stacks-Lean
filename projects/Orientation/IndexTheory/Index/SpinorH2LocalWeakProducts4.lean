import IndexTheory.Index.SpinorH2FirstJetL4Four
import IndexTheory.Index.SpinorH1LocalProducts4
import IndexTheory.Index.VectorWeakDerivative


/-! A genuine bilinear weak product rule from the same two smooth sequences.
The limits are actual ordinary Lp4 classes, and value/derivative products are
literal holderL outputs in ordinary Lp2. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.LocalWeakProduct
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (r := 4) (by norm_num)).symm
  rw [h4, ← ENNReal.coe_inv_two, ← ENNReal.coe_add]
  exact_mod_cast (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)⟩
variable {F G W : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (B : F →L[ℝ] G →L[ℝ] W)

/-- The literal holderL product of two toLp classes is the toLp class of the
actual pointwise bilinear product. -/
theorem holderL_toLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → F} {g : α → G} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    B.holderL μ 4 4 2 (hf.toLp f) (hg.toLp g) =
      (B.memLp_of_bilin 2 hf hg).toLp (fun x => B (f x) (g x)) := by
  rw [ContinuousLinearMap.holderL_apply_apply]
  apply Lp.ext
  filter_upwards [B.coeFn_holder (r := 2) (hf.toLp f) (hg.toLp g), hf.coeFn_toLp,
    hg.coeFn_toLp, (B.memLp_of_bilin 2 hf hg).coeFn_toLp] with x hB hf hg hp
  rw [hB,hf,hg,hp]

/-- Continuity of the actual Hölder product on two converging ordinary Lp4
families, for an arbitrary common filter and measure. -/
theorem tendsto_holderL {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    {l : Filter β} {f : β → Lp F 4 μ} {g : β → Lp G 4 μ}
    {U : Lp F 4 μ} {V : Lp G 4 μ}
    (hf : Tendsto f l (𝓝 U)) (hg : Tendsto g l (𝓝 V)) :
    Tendsto (fun n => B.holderL μ 4 4 2 (f n) (g n)) l
      (𝓝 (B.holderL μ 4 4 2 U V)) := by
  let H : Lp F 4 μ →L[ℝ] Lp G 4 μ →L[ℝ] Lp W 2 μ := B.holderL μ 4 4 2
  change Tendsto (fun n => H (f n) (g n)) l (𝓝 (H U V))
  have hc : Continuous (fun z : Lp F 4 μ × Lp G 4 μ => H z.1 z.2) := H.continuous₂
  have hp : Tendsto (fun n => (f n, g n)) l (𝓝 (U,V)) := hf.prodMk_nhds hg
  have ht := (hc.tendsto (U,V)).comp hp
  simpa only [Function.comp_def] using ht

/-- Actual differentiation of the bilinear product in any fixed direction. -/
theorem fderiv_bilinear_apply {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → G}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => B (f y) (g y)) x v =
      B (fderiv ℝ f x v) (g x) + B (f x) (fderiv ℝ g x v) := by
  rw [B.fderiv_of_bilinear hf hg]
  change B (f x) (fderiv ℝ g x v) + B (fderiv ℝ f x v) (g x) = _
  exact add_comm _ _

/-- Both the product and its actual first partial are L2, derived from the
four genuine L4 memberships and the classical bilinear derivative formula. -/
theorem bilinear_memLp_and_partial {d : ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → G}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf4 : MemLp f 4 volume) (hg4 : MemLp g 4 volume)
    (hdf4 : MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 4 volume)
    (hdg4 : MemLp (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) 4 volume) :
    MemLp (fun x => B (f x) (g x)) 2 volume ∧
    MemLp (fun x => fderiv ℝ (fun y => B (f y) (g y)) x
      (EuclideanSpace.single i 1)) 2 volume := by
  refine ⟨B.memLp_of_bilin 2 hf4 hg4, ?_⟩
  have h := (B.memLp_of_bilin 2 hdf4 hg4).add (B.memLp_of_bilin 2 hf4 hdg4)
  have he : (fun x => fderiv ℝ (fun y => B (f y) (g y)) x
      (EuclideanSpace.single i 1)) =
      (fun x => B (fderiv ℝ f x (EuclideanSpace.single i 1)) (g x) +
        B (f x) (fderiv ℝ g x (EuclideanSpace.single i 1))) := by
    funext x
    exact fderiv_bilinear_apply B (hf.differentiable (by simp)).differentiableAt
      (hg.differentiable (by simp)).differentiableAt _
  rw [he]
  exact h

/-- Same-sequence L4 convergence of the two values and their actual partials
produces the derivative-first scalar weak identity for the literal holderL
product and literal sum of its two holderL derivative terms. -/
theorem hasWeakPartialDeriv_holder_of_smooth_tendsto {d : ℕ} (i : Fin d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → F}
    {g : ℕ → EuclideanSpace ℝ (Fin d) → G}
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (hg : ∀ n, ContDiff ℝ 1 (g n))
    (hf4 : ∀ n, MemLp (f n) 4 volume) (hg4 : ∀ n, MemLp (g n) 4 volume)
    (hdf4 : ∀ n, MemLp
      (fun x => fderiv ℝ (f n) x (EuclideanSpace.single i 1)) 4 volume)
    (hdg4 : ∀ n, MemLp
      (fun x => fderiv ℝ (g n) x (EuclideanSpace.single i 1)) 4 volume)
    {U Ui : Lp F 4 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {V Vi : Lp G 4 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfU : Tendsto (fun n => (hf4 n).toLp (f n)) atTop (𝓝 U))
    (hgV : Tendsto (fun n => (hg4 n).toLp (g n)) atTop (𝓝 V))
    (hdfUi : Tendsto (fun n => (hdf4 n).toLp
      (fun x => fderiv ℝ (f n) x (EuclideanSpace.single i 1))) atTop (𝓝 Ui))
    (hdgVi : Tendsto (fun n => (hdg4 n).toLp
      (fun x => fderiv ℝ (g n) x (EuclideanSpace.single i 1))) atTop (𝓝 Vi)) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L ((B.holderL volume 4 4 2 Ui V + B.holderL volume 4 4 2 U Vi) x))
      (fun x => L (B.holderL volume 4 4 2 U V x)) Set.univ := by
  let p : ℕ → EuclideanSpace ℝ (Fin d) → W := fun n x => B (f n x) (g n x)
  have hp (n) : ContDiff ℝ 1 (p n) := (B.contDiff.comp (hf n)).clm_apply (hg n)
  have hp2 (n) : MemLp (p n) 2 volume :=
    (bilinear_memLp_and_partial B i (hf n) (hg n) (hf4 n) (hg4 n) (hdf4 n) (hdg4 n)).1
  have hdp2 (n) : MemLp
      (fun x => fderiv ℝ (p n) x (EuclideanSpace.single i 1)) 2 volume :=
    (bilinear_memLp_and_partial B i (hf n) (hg n) (hf4 n) (hg4 n) (hdf4 n) (hdg4 n)).2
  have hvalue (n) : (hp2 n).toLp (p n) =
      B.holderL volume 4 4 2 ((hf4 n).toLp (f n)) ((hg4 n).toLp (g n)) :=
    (holderL_toLp B volume (hf4 n) (hg4 n)).symm
  have hderiv (n) : (hdp2 n).toLp
      (fun x => fderiv ℝ (p n) x (EuclideanSpace.single i 1)) =
      B.holderL volume 4 4 2 ((hdf4 n).toLp _) ((hg4 n).toLp (g n)) +
      B.holderL volume 4 4 2 ((hf4 n).toLp (f n)) ((hdg4 n).toLp _) := by
    apply Lp.ext
    filter_upwards [(hdp2 n).coeFn_toLp,
      Lp.coeFn_add
        (B.holderL volume 4 4 2 ((hdf4 n).toLp _) ((hg4 n).toLp (g n)))
        (B.holderL volume 4 4 2 ((hf4 n).toLp (f n)) ((hdg4 n).toLp _)),
      B.coeFn_holder (r := 2) ((hdf4 n).toLp _) ((hg4 n).toLp (g n)),
      B.coeFn_holder (r := 2) ((hf4 n).toLp (f n)) ((hdg4 n).toLp _),
      (hf4 n).coeFn_toLp, (hg4 n).coeFn_toLp,
      (hdf4 n).coeFn_toLp, (hdg4 n).coeFn_toLp]
      with x hdx hsum hfirst hsecond hfx hgx hdfx hdgx
    rw [hdx, hsum, Pi.add_apply]
    simp only [ContinuousLinearMap.holderL_apply_apply]
    rw [hfirst, hsecond, hfx, hgx, hdfx, hdgx]
    exact fderiv_bilinear_apply B
      ((hf n).differentiable (by simp)).differentiableAt
      ((hg n).differentiable (by simp)).differentiableAt _
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume
    i hp hp2 hdp2
  · simpa only [hvalue] using tendsto_holderL B volume hfU hgV
  · simpa only [hderiv] using
      (tendsto_holderL B volume hdfUi hgV).add (tendsto_holderL B volume hfU hdgVi)

end IndexTheory.Index.LocalWeakProduct

noncomputable section
namespace IndexTheory.Index.LocalWeakProductBounds
open MeasureTheory
open scoped ENNReal
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
  {F W X : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (B : F →L[ℝ] F →L[ℝ] W) (S T : X →L[ℝ] Lp F 4 μ)

theorem norm_product_and_derivative_le :
    ‖LocalL4Products.product μ B S S‖ ≤ ‖B‖ * (‖S‖^2 + 2 * ‖S‖ * ‖T‖) ∧
    ‖LocalL4Products.product μ B T S + LocalL4Products.product μ B S T‖ ≤
      ‖B‖ * (‖S‖^2 + 2 * ‖S‖ * ‖T‖) := by
  constructor
  · calc
      _ ≤ ‖B‖ * ‖S‖ * ‖S‖ := LocalL4Products.norm_product_le μ B S S
      _ = ‖B‖ * ‖S‖^2 := by ring
      _ ≤ ‖B‖ * (‖S‖^2 + 2 * ‖S‖ * ‖T‖) := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) B.opNorm_nonneg
  · calc
      _ ≤ ‖LocalL4Products.product μ B T S‖ + ‖LocalL4Products.product μ B S T‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖B‖ * ‖T‖ * ‖S‖ + ‖B‖ * ‖S‖ * ‖T‖ :=
        add_le_add (LocalL4Products.norm_product_le μ B T S) (LocalL4Products.norm_product_le μ B S T)
      _ = ‖B‖ * (2 * ‖S‖ * ‖T‖) := by ring
      _ ≤ ‖B‖ * (‖S‖^2 + 2 * ‖S‖ * ‖T‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg ‖S‖)) B.opNorm_nonneg
end IndexTheory.Index.LocalWeakProductBounds

noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionH2WeakProduct
open Bundle MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2
open HermitianSectionChartL4 HermitianSectionDerivativeL4
open scoped Manifold ContDiff Topology ENNReal NNReal
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (r := 4) (by norm_num)).symm
  rw [h4, ← ENNReal.coe_inv_two, ← ENNReal.coe_add]
  exact_mod_cast (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
  [SecondCountableTopology F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
  (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (hc : tsupport χ ⊆ (chartAt H c).source)
  (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet)
private local instance : NormedSpace ℂ (H2 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [SecondCountableTopology F] in
/-- Original H2 density, used simultaneously for value and first derivative,
identifies the weak derivative of the literal Holder product. Smooth agreements
are inputs only to this generic extension lemma; actual spinor endpoints below
construct both bounded maps and their agreements. -/
theorem hasWeakPartialDeriv_product_of_smooth_values
    (i : Fin (Module.finrank ℝ E))
    (S T : H2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Lp F 4 (volume : Measure EuStd))
    (hS : ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      S (smoothEmbeddingH2 I g ρ a b ha hb s) = smoothChartL4 I g c d hχ hc hd s)
    (hT : ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      T (smoothEmbeddingH2 I g ρ a b ha hb s) =
        smoothDerivativeL4 I g c d hχ hc hd (EuclideanSpace.single i 1) s)
    (B : F →L[ℝ] F →L[ℝ] W) (u v : H2 (F := F) (V := V) I g ρ a b ha hb) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (((B.holderL volume 4 4 2) (T u) (S v) +
        (B.holderL volume 4 4 2) (S u) (T v)) y))
      (fun y => L ((B.holderL volume 4 4 2) (S u) (S v) y)) Set.univ := by
  obtain ⟨s,hs⟩ := exists_smooth_sequence I g ρ a b ha hb u
  obtain ⟨t,ht⟩ := exists_smooth_sequence I g ρ a b ha hb v
  have hs' : Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr hs
  have ht' : Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (t n)) atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr ht
  let f := fun n => chartCoordinatesLinear I c d χ (toSection I _ (s n))
  let k := fun n => chartCoordinatesLinear I c d χ (toSection I _ (t n))
  have hf (n) : ContDiff ℝ 1 (f n) :=
    (chartCoordinates_contDiff I c d hχ hc hd (toSection I _ (s n))).of_le (by simp)
  have hk (n) : ContDiff ℝ 1 (k n) :=
    (chartCoordinates_contDiff I c d hχ hc hd (toSection I _ (t n))).of_le (by simp)
  have hf4 (n) : MemLp (f n) 4 volume := chartCoordinates_memLp_four I c d hχ hc hd (toSection I _ (s n))
  have hk4 (n) : MemLp (k n) 4 volume := chartCoordinates_memLp_four I c d hχ hc hd (toSection I _ (t n))
  have hdf4 (n) : MemLp (fun y => fderiv ℝ (f n) y (EuclideanSpace.single i 1)) 4 volume :=
    derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ (s n)) _
  have hdk4 (n) : MemLp (fun y => fderiv ℝ (k n) y (EuclideanSpace.single i 1)) 4 volume :=
    derivativeCoordinates_memLp_four I c d hχ hc hd (toSection I _ (t n)) _
  have hfS : Tendsto (fun n => (hf4 n).toLp (f n)) atTop (𝓝 (S u)) := by
    have heq (n) : (hf4 n).toLp (f n) = S (smoothEmbeddingH2 I g ρ a b ha hb (s n)) :=
      (hS (s n)).symm
    simp_rw [heq]
    exact (S.continuous.tendsto u).comp hs'
  have hkS : Tendsto (fun n => (hk4 n).toLp (k n)) atTop (𝓝 (S v)) := by
    have heq (n) : (hk4 n).toLp (k n) = S (smoothEmbeddingH2 I g ρ a b ha hb (t n)) :=
      (hS (t n)).symm
    simp_rw [heq]
    exact (S.continuous.tendsto v).comp ht'
  have hdfT : Tendsto (fun n => (hdf4 n).toLp _) atTop (𝓝 (T u)) := by
    have heq (n) : (hdf4 n).toLp _ = T (smoothEmbeddingH2 I g ρ a b ha hb (s n)) :=
      (hT (s n)).symm
    simp_rw [heq]
    exact (T.continuous.tendsto u).comp hs'
  have hdkT : Tendsto (fun n => (hdk4 n).toLp _) atTop (𝓝 (T v)) := by
    have heq (n) : (hdk4 n).toLp _ = T (smoothEmbeddingH2 I g ρ a b ha hb (t n)) :=
      (hT (t n)).symm
    simp_rw [heq]
    exact (T.continuous.tendsto v).comp ht'
  exact LocalWeakProduct.hasWeakPartialDeriv_holder_of_smooth_tendsto
    B i hf hk hf4 hk4 hdf4 hdk4 hfS hkS hdfT hdkT

end IndexTheory.Index.HermitianSectionH2WeakProduct

noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H2LocalWeakProducts4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionH2 HermitianSectionChartL2 WeakDirac4
open HermitianSectionDerivativeL4 HermitianSectionChartL4
open scoped Manifold ContDiff Topology ENNReal NNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance positiveH2NormedSpace :
    NormedSpace ℂ (H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance
private local instance negativeH2NormedSpace :
    NormedSpace ℂ (H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance

private local instance : NormedSpace ℂ
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance

private local instance : NormedSpace ℂ
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance


private local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (r := 4) (by norm_num)).symm
  rw [h4, ← ENNReal.coe_inv_two, ← ENNReal.coe_add]
  exact_mod_cast (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)⟩
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

include q hm hq in
/-- Actual original-H2 local bilinear products have the genuine weak product
rule in ordinary L2. The value and derivative bounds are uniform before either
input and the pairing B; no weak jet or convergence is assumed. -/
theorem exists_positive_local_weak_product
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
    (i : Fin (Module.finrank ℝ E4)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : positiveSpinors →L[ℝ] positiveSpinors →L[ℝ] W,
      ∃ P D : H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℝ]
        H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb →L[ℝ]
        Lp W 2 (volume : Measure EuStd),
      (∀ u v, (P u v : EuStd → W) =ᵐ[volume] fun y =>
        B (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u) y)
          (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb v) y)) ∧
      (∀ u v, (D u v : EuStd → W) =ᵐ[volume] fun y =>
        B (H1ChartDerivatives4.positiveDerivative A g q R ρ a b ha hb c d χ hc hd (dirs i)
            (toH1 I g ρ a b ha hb u) y)
          (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb v) y) +
        B (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u) y)
          (H1ChartDerivatives4.positiveDerivative A g q R ρ a b ha hb c d χ hc hd (dirs i)
            (toH1 I g ρ a b ha hb v) y)) ∧
      (∀ u v (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
        (fun y => L (D u v y)) (fun y => L (P u v y)) Set.univ) ∧
      (∀ s t : PositiveSmoothL2 C g,
        (P (smoothEmbeddingH2 I g ρ a b ha hb s)
          (smoothEmbeddingH2 I g ρ a b ha hb t) : EuStd → W) =ᵐ[volume] fun y =>
          (χ ((extChartAt I c).symm (toEuclidean.symm y)))^2 •
          B (chartCoordinatesLinear I c d (fun _ => 1) (toSection I _ s) y)
            (chartCoordinatesLinear I c d (fun _ => 1) (toSection I _ t) y)) ∧
      ‖P‖ ≤ ‖B‖ * K ∧ ‖D‖ ≤ ‖B‖ * K := by
  have hVInfo := ChartL4Four.exists_unique_positive_chartL4 A g q R ρ a b ha hb c d χ hc hd
  rcases hVInfo with ⟨KV,hKV,V,⟨hVs,hVae,hVnorm⟩,_⟩
  have hTInfo := FirstJetL4Four.exists_unique_positive_H2_derivativeL4
    g q hm hq ρ a b ha hb c d χ hc hd (dirs i) A R
  rcases hTInfo with ⟨KT,hKT,T,⟨hTs,hTae,hTnorm⟩,_⟩
  let S := V.comp (toH1 I g ρ a b ha hb)
  let Sr := S.restrictScalars ℝ
  let Tr := T.restrictScalars ℝ
  have hSae (u) : (S u : EuStd → positiveSpinors) =ᵐ[volume]
      (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u) : EuStd → positiveSpinors) :=
    hVae (toH1 I g ρ a b ha hb u)
  have hSs (s : PositiveSmoothL2 C g) : S (smoothEmbeddingH2 I g ρ a b ha hb s) =
      smoothChartL4 I g c d χ.contMDiff hc hd s := hVs s
  let K := ‖Sr‖^2 + 2 * ‖Sr‖ * ‖Tr‖
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro B
  let P := LocalL4Products.product volume B Sr Sr
  let D := LocalL4Products.product volume B Tr Sr + LocalL4Products.product volume B Sr Tr
  have hP (u v) : (P u v : EuStd → W) =ᵐ[volume] fun y =>
      B (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u) y)
        (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb v) y) :=
    LocalL4Products.product_apply_ae_of_ae volume B Sr Sr u v (hSae u) (hSae v)
  refine ⟨P,D,hP,?_,?_,?_,?_,?_⟩
  · intro u v
    have hleft := LocalL4Products.product_apply_ae_of_ae volume B Tr Sr u v (hTae u) (hSae v)
    have hright := LocalL4Products.product_apply_ae_of_ae volume B Sr Tr u v (hSae u) (hTae v)
    filter_upwards [hleft,hright,
      Lp.coeFn_add (LocalL4Products.product volume B Tr Sr u v)
        (LocalL4Products.product volume B Sr Tr u v)] with y hl hr hadd
    change (LocalL4Products.product volume B Tr Sr u v +
      LocalL4Products.product volume B Sr Tr u v) y = _
    exact hadd.trans (congrArg₂ (fun x z : W => x + z) hl hr)
  · intro u v
    exact HermitianSectionH2WeakProduct.hasWeakPartialDeriv_product_of_smooth_values
      I g ρ a b ha hb c d χ.contMDiff hc hd i S T hSs hTs B u v
  · intro s t
    have hsT : (Sr (smoothEmbeddingH2 I g ρ a b ha hb s) : EuStd → positiveSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c d χ (toSection I _ s) := by
      change (S (smoothEmbeddingH2 I g ρ a b ha hb s) : EuStd → positiveSpinors) =ᵐ[volume] _
      rw [hSs]
      exact (chartCoordinates_memLp_four I c d χ.contMDiff hc hd (toSection I _ s)).coeFn_toLp
    have htT : (Sr (smoothEmbeddingH2 I g ρ a b ha hb t) : EuStd → positiveSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c d χ (toSection I _ t) := by
      change (S (smoothEmbeddingH2 I g ρ a b ha hb t) : EuStd → positiveSpinors) =ᵐ[volume] _
      rw [hSs]
      exact (chartCoordinates_memLp_four I c d χ.contMDiff hc hd (toSection I _ t)).coeFn_toLp
    have hraw := LocalL4Products.product_apply_ae_of_ae volume B Sr Sr
      (smoothEmbeddingH2 I g ρ a b ha hb s) (smoothEmbeddingH2 I g ρ a b ha hb t) hsT htT
    filter_upwards [hraw] with y hy
    rw [hy]
    exact ChartCutoffPairing.pairing_same_cutoff_coordinates I B c d χ (toSection I _ s) (toSection I _ t) y
  · exact (LocalWeakProductBounds.norm_product_and_derivative_le volume B Sr Tr).1
  · exact (LocalWeakProductBounds.norm_product_and_derivative_le volume B Sr Tr).2

include q hm hq in
/-- Actual original-H2 local bilinear products have the genuine weak product
rule in ordinary L2. The value and derivative bounds are uniform before either
input and the pairing B; no weak jet or convergence is assumed. -/
theorem exists_negative_local_weak_product
    (A : SpinCConnectionForms4 C) (R : SpinCFrameRegularity4 A g q)
    (i : Fin (Module.finrank ℝ E4)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : negativeSpinors →L[ℝ] negativeSpinors →L[ℝ] W,
      ∃ P D : H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℝ]
        H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb →L[ℝ]
        Lp W 2 (volume : Measure EuStd),
      (∀ u v, (P u v : EuStd → W) =ᵐ[volume] fun y =>
        B (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u) y)
          (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb v) y)) ∧
      (∀ u v, (D u v : EuStd → W) =ᵐ[volume] fun y =>
        B (H1ChartDerivatives4.negativeDerivative A g q R ρ a b ha hb c d χ hc hd (dirs i)
            (toH1 I g ρ a b ha hb u) y)
          (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb v) y) +
        B (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u) y)
          (H1ChartDerivatives4.negativeDerivative A g q R ρ a b ha hb c d χ hc hd (dirs i)
            (toH1 I g ρ a b ha hb v) y)) ∧
      (∀ u v (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
        (fun y => L (D u v y)) (fun y => L (P u v y)) Set.univ) ∧
      (∀ s t : NegativeSmoothL2 C g,
        (P (smoothEmbeddingH2 I g ρ a b ha hb s)
          (smoothEmbeddingH2 I g ρ a b ha hb t) : EuStd → W) =ᵐ[volume] fun y =>
          (χ ((extChartAt I c).symm (toEuclidean.symm y)))^2 •
          B (chartCoordinatesLinear I c d (fun _ => 1) (toSection I _ s) y)
            (chartCoordinatesLinear I c d (fun _ => 1) (toSection I _ t) y)) ∧
      ‖P‖ ≤ ‖B‖ * K ∧ ‖D‖ ≤ ‖B‖ * K := by
  have hVInfo := ChartL4Four.exists_unique_negative_chartL4 A g q R ρ a b ha hb c d χ hc hd
  rcases hVInfo with ⟨KV,hKV,V,⟨hVs,hVae,hVnorm⟩,_⟩
  have hTInfo := FirstJetL4Four.exists_unique_negative_H2_derivativeL4
    g q hm hq ρ a b ha hb c d χ hc hd (dirs i) A R
  rcases hTInfo with ⟨KT,hKT,T,⟨hTs,hTae,hTnorm⟩,_⟩
  let S := V.comp (toH1 I g ρ a b ha hb)
  let Sr := S.restrictScalars ℝ
  let Tr := T.restrictScalars ℝ
  have hSae (u) : (S u : EuStd → negativeSpinors) =ᵐ[volume]
      (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u) : EuStd → negativeSpinors) :=
    hVae (toH1 I g ρ a b ha hb u)
  have hSs (s : NegativeSmoothL2 C g) : S (smoothEmbeddingH2 I g ρ a b ha hb s) =
      smoothChartL4 I g c d χ.contMDiff hc hd s := hVs s
  let K := ‖Sr‖^2 + 2 * ‖Sr‖ * ‖Tr‖
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro B
  let P := LocalL4Products.product volume B Sr Sr
  let D := LocalL4Products.product volume B Tr Sr + LocalL4Products.product volume B Sr Tr
  have hP (u v) : (P u v : EuStd → W) =ᵐ[volume] fun y =>
      B (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb u) y)
        (chartL2 I g c d χ.contMDiff hc hd (HermitianSectionH2.inclusion I g ρ a b ha hb v) y) :=
    LocalL4Products.product_apply_ae_of_ae volume B Sr Sr u v (hSae u) (hSae v)
  refine ⟨P,D,hP,?_,?_,?_,?_,?_⟩
  · intro u v
    have hleft := LocalL4Products.product_apply_ae_of_ae volume B Tr Sr u v (hTae u) (hSae v)
    have hright := LocalL4Products.product_apply_ae_of_ae volume B Sr Tr u v (hSae u) (hTae v)
    filter_upwards [hleft,hright,
      Lp.coeFn_add (LocalL4Products.product volume B Tr Sr u v)
        (LocalL4Products.product volume B Sr Tr u v)] with y hl hr hadd
    change (LocalL4Products.product volume B Tr Sr u v +
      LocalL4Products.product volume B Sr Tr u v) y = _
    exact hadd.trans (congrArg₂ (fun x z : W => x + z) hl hr)
  · intro u v
    exact HermitianSectionH2WeakProduct.hasWeakPartialDeriv_product_of_smooth_values
      I g ρ a b ha hb c d χ.contMDiff hc hd i S T hSs hTs B u v
  · intro s t
    have hsT : (Sr (smoothEmbeddingH2 I g ρ a b ha hb s) : EuStd → negativeSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c d χ (toSection I _ s) := by
      change (S (smoothEmbeddingH2 I g ρ a b ha hb s) : EuStd → negativeSpinors) =ᵐ[volume] _
      rw [hSs]
      exact (chartCoordinates_memLp_four I c d χ.contMDiff hc hd (toSection I _ s)).coeFn_toLp
    have htT : (Sr (smoothEmbeddingH2 I g ρ a b ha hb t) : EuStd → negativeSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c d χ (toSection I _ t) := by
      change (S (smoothEmbeddingH2 I g ρ a b ha hb t) : EuStd → negativeSpinors) =ᵐ[volume] _
      rw [hSs]
      exact (chartCoordinates_memLp_four I c d χ.contMDiff hc hd (toSection I _ t)).coeFn_toLp
    have hraw := LocalL4Products.product_apply_ae_of_ae volume B Sr Sr
      (smoothEmbeddingH2 I g ρ a b ha hb s) (smoothEmbeddingH2 I g ρ a b ha hb t) hsT htT
    filter_upwards [hraw] with y hy
    rw [hy]
    exact ChartCutoffPairing.pairing_same_cutoff_coordinates I B c d χ (toSection I _ s) (toSection I _ t) y
  · exact (LocalWeakProductBounds.norm_product_and_derivative_le volume B Sr Tr).1
  · exact (LocalWeakProductBounds.norm_product_and_derivative_le volume B Sr Tr).2

end IndexTheory.Index.Spin4.H2LocalWeakProducts4
