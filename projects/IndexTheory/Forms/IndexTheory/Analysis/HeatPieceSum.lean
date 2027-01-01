import IndexTheory.Analysis.FibreKernelTranspose
import IndexTheory.Analysis.LeviTransposeY
import IndexTheory.Analysis.LeviHeatSymmetry
import IndexTheory.Geometry.InteriorHeatPackage

/-! # Adding geometric pieces of a Levi parametrix

Receives the OSO lp2/lp3 assembly proofs, using ordinary pointwise kernel addition
and allowing each piece its own quantitative bound. The complementary transition
zone makes the transposed-residual composition vanish exactly.
-/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction RealInnerProductSpace
namespace IndexTheory

namespace LeviHeat

open KernelBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))} {T A₁ A₂ a β : ℝ}
  {N : X → V →L[ℝ] V} {Zt : Set X}
  {Q₁ Q₂ : ℝ → X → X → (V →L[ℝ] V)} {w₁ w₂ : X → ℝ}

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V] in
private theorem continuousOn_kernel_add {K₁ K₂ : ℝ → X → X → (V →L[ℝ] V)}
    (h₁ : ContinuousOn (fun q : ℝ × X × X => K₁ q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (h₂ : ContinuousOn (fun q : ℝ × X × X => K₂ q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × X × X => (K₁ + K₂) q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) :=
  h₁.add h₂

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- Kernel columns paired with a continuous function are integrable. -/
private theorem integrable_colPair_integrand {K : ℝ → X → X → (V →L[ℝ] V)}
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hP : Continuous P) {k : X → V} (hk : Continuous k) {τ : ℝ} (hτ : 0 < τ) (y : X) (b : V) :
    Integrable (fun x => P x (K τ x y b) (k x)) μ := by
  have hc : Continuous fun x => K τ x y := hK.comp_continuous
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)) fun _ => ⟨hτ, mem_univ _⟩
  have hf : Continuous fun x => P x (K τ x y b) (k x) :=
    (hP.clm_apply (hc.clm_apply continuous_const)).clm_apply hk
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => hC x (mem_univ x))

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ V] in
private theorem colPair_kernel_add {K₁ K₂ : ℝ → X → X → (V →L[ℝ] V)}
    (h₁ : ContinuousOn (fun q : ℝ × X × X => K₁ q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (h₂ : ContinuousOn (fun q : ℝ × X × X => K₂ q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hP : Continuous P) {k : X → V} (hk : Continuous k) {τ : ℝ} (hτ : 0 < τ) (y : X) (b : V) :
    Volterra.colPair μ P ((K₁ + K₂)) k τ y b =
      Volterra.colPair μ P K₁ k τ y b + Volterra.colPair μ P K₂ k τ y b := by
  unfold Volterra.colPair
  simp only [Pi.add_apply]
  rw [← integral_add (integrable_colPair_integrand h₁ hP hk hτ y b)
    (integrable_colPair_integrand h₂ hP hk hτ y b)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [_root_.add_apply, map_add]

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- **The sum of two pieces satisfies the parametrix hypotheses.** -/
theorem InteriorPiece.parametrixHyp_add
    (p₁ : InteriorPiece μ P S T A₁ a β Q₁ w₁ N Zt) (p₂ : InteriorPiece μ P S T A₂ a β Q₂ w₂ N Zt)
    (hT : 0 < T) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (ha : 0 < a) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Volterra.ParametrixHyp μ ((Q₁ + Q₂)) ((p₁.R + p₂.R)) T (A₁ + A₂) a β where
  hT := hT
  hA := by linarith
  ha := ha
  hβ0 := hβ0
  hβ1 := hβ1
  hQc := continuousOn_kernel_add p₁.hGc p₂.hGc
  hRc := continuousOn_kernel_add p₁.hRc p₂.hRc
  hR := fun t ht x y => by
    refine (norm_add_le _ _).trans ?_
    have := p₁.hR t ht x y
    have := p₂.hR t ht x y
    linarith
  hrow := fun t ht x => by
    have hc : ∀ {K : ℝ → X → X → (V →L[ℝ] V)},
        ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) →
        Integrable (fun z => ‖K t x z‖) μ := fun {K} hK => by
      have hc : Continuous fun z => K t x z := hK.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ => ⟨ht.1, mem_univ _⟩
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.norm.continuousOn
      exact Integrable.of_bound hc.norm.aestronglyMeasurable C
        (Eventually.of_forall fun z => hC z (mem_univ z))
    calc ∫ z, ‖(Q₁ + Q₂) t x z‖ ∂μ ≤ ∫ z, (‖Q₁ t x z‖ + ‖Q₂ t x z‖) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((hc p₁.hGc).add (hc p₂.hGc)) (Eventually.of_forall fun z => norm_add_le _ _)
      _ = ∫ z, ‖Q₁ t x z‖ ∂μ + ∫ z, ‖Q₂ t x z‖ ∂μ := integral_add (hc p₁.hGc) (hc p₂.hGc)
      _ ≤ A₁ * t ^ (-β) + A₂ * t ^ (-β) := add_le_add (p₁.hrow t ht x) (p₂.hrow t ht x)
      _ = (A₁ + A₂) * t ^ (-β) := by ring
  hcol := fun t ht z => by
    have hc : ∀ {K : ℝ → X → X → (V →L[ℝ] V)},
        ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) →
        Integrable (fun x => ‖K t x z‖) μ := fun {K} hK => by
      have hc : Continuous fun x => K t x z := hK.comp_continuous
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)) fun _ => ⟨ht.1, mem_univ _⟩
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.norm.continuousOn
      exact Integrable.of_bound hc.norm.aestronglyMeasurable C
        (Eventually.of_forall fun x => hC x (mem_univ x))
    calc ∫ x, ‖(Q₁ + Q₂) t x z‖ ∂μ ≤ ∫ x, (‖Q₁ t x z‖ + ‖Q₂ t x z‖) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((hc p₁.hGc).add (hc p₂.hGc)) (Eventually.of_forall fun x => norm_add_le _ _)
      _ = ∫ x, ‖Q₁ t x z‖ ∂μ + ∫ x, ‖Q₂ t x z‖ ∂μ := integral_add (hc p₁.hGc) (hc p₂.hGc)
      _ ≤ A₁ * t ^ (-β) + A₂ * t ^ (-β) := add_le_add (p₁.hcol t ht z) (p₂.hcol t ht z)
      _ = (A₁ + A₂) * t ^ (-β) := by ring

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- **The core tests are weak heat tests for the sum** when the weights add up to `1`. -/
private theorem InteriorPiece.weakHeatTest_add
    (p₁ : InteriorPiece μ P S T A₁ a β Q₁ w₁ N Zt) (p₂ : InteriorPiece μ P S T A₂ a β Q₂ w₂ N Zt)
    (hP : Continuous P) (hw : ∀ y, w₁ y + w₂ y = 1) {q : (X →ᵇ V) × (X →ᵇ V)} (hq : q ∈ S) :
    Volterra.WeakHeatTest μ P ((Q₁ + Q₂)) ((p₁.R + p₂.R)) T q.1 q.2 where
  hh := q.1.continuous
  hLh := q.2.continuous
  hW := fun y b t ht => by
    have hev : (fun r => Volterra.colPair μ P ((Q₁ + Q₂)) q.1 r y b) =ᶠ[𝓝 t]
        fun r => Volterra.colPair μ P Q₁ q.1 r y b + Volterra.colPair μ P Q₂ q.1 r y b := by
      filter_upwards [Ioi_mem_nhds ht.1] with r hr
      exact colPair_kernel_add p₁.hGc p₂.hGc hP q.1.continuous hr y b
    refine ((p₁.hW q hq y b t ht).add (p₂.hW q hq y b t ht)).congr_of_eventuallyEq hev
      |>.congr_deriv ?_
    rw [colPair_kernel_add p₁.hRc p₂.hRc hP q.1.continuous ht.1,
      colPair_kernel_add p₁.hGc p₂.hGc hP q.2.continuous ht.1]
    ring
  hI := fun y b => by
    have h := (p₁.hI q hq y b).add (p₂.hI q hq y b)
    rw [← add_mul, hw, one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (colPair_kernel_add p₁.hGc p₂.hGc hP q.1.continuous hr y b).symm

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] in
/-- **The `y`-side identity for the sum**, with `R′` the `P`-transpose of the summed transposed
residual. -/
private theorem InteriorPiece.hy_add (hP : FibreTransport.PosPairing P)
    (p₁ : InteriorPiece μ P S T A₁ a β Q₁ w₁ N Zt) (p₂ : InteriorPiece μ P S T A₂ a β Q₂ w₂ N Zt)
    {q : (X →ᵇ V) × (X →ᵇ V)} (hq : q ∈ S) :
    ∀ τ ∈ Ioo 0 T, ∀ x, HasDerivAt (fun τ => ∫ z, (Q₁ + Q₂) τ x z (q.1 z) ∂μ)
      (-(∫ z, (Q₁ + Q₂) τ x z (q.2 z) ∂μ) +
        ∫ z, FibreTransport.transposeKernel hP ((p₁.RT + p₂.RT)) τ x z (q.1 z) ∂μ) τ := by
  refine hy_of_transpose μ hP.pos (QT := (p₁.GT + p₂.GT)) (RT := (p₁.RT + p₂.RT))
    (continuousOn_kernel_add p₁.hGc p₂.hGc)
    (FibreTransport.continuousOn_transposeKernel hP (continuousOn_kernel_add p₁.hRTc p₂.hRTc))
    (fun τ x z a b => ?_) (fun τ x z a b => FibreTransport.transposeKernel_dual hP _ τ x z a b)
    q.1.continuous q.2.continuous (fun x a t ht => ?_)
  · simp only [Pi.add_apply, _root_.add_apply, map_add, p₁.hdual, p₂.hdual]
  · have hev : (fun r => Volterra.colPair μ P ((p₁.GT + p₂.GT)) q.1 r x a) =ᶠ[𝓝 t]
        fun r => Volterra.colPair μ P p₁.GT q.1 r x a + Volterra.colPair μ P p₂.GT q.1 r x a := by
      filter_upwards [Ioi_mem_nhds ht.1] with r hr
      exact colPair_kernel_add p₁.hGTc p₂.hGTc hP.cont q.1.continuous hr x a
    refine ((p₁.hWT q hq x a t ht).add (p₂.hWT q hq x a t ht)).congr_of_eventuallyEq hev
      |>.congr_deriv ?_
    rw [colPair_kernel_add p₁.hRTc p₂.hRTc hP.cont q.1.continuous ht.1,
      colPair_kernel_add p₁.hGTc p₂.hGTc hP.cont q.2.continuous ht.1]
    ring

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [IsFiniteMeasure μ] [FiniteDimensional ℝ V] in
/-- Columns of a summed kernel are sums of columns. -/
private theorem kcol_kernelHat_add {K₁ K₂ : ℝ → X → X → (V →L[ℝ] V)}
    (h₁ : ContinuousOn (fun q : ℝ × X × X => K₁ q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (h₂ : ContinuousOn (fun q : ℝ × X × X => K₂ q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {τ : ℝ} (hτ : 0 < τ) (z : X) (v : V) :
    kcol (Volterra.kernelHat ((K₁ + K₂)) (continuousOn_kernel_add h₁ h₂) τ) z v =
      kcol (Volterra.kernelHat K₁ h₁ τ) z v + kcol (Volterra.kernelHat K₂ h₂ τ) z v := by
  ext x
  simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, kcol_apply,
    Volterra.kernelHat_apply hτ, Pi.add_apply, _root_.add_apply]

end LeviHeat

namespace LeviHeat

open KernelBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))} {T A₁ A₂ a β : ℝ}
  {N : X → V →L[ℝ] V} {Zt : Set X}
  {Q₁ Q₂ : ℝ → X → X → (V →L[ℝ] V)} {w₁ w₂ : X → ℝ}

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem InteriorPiece.hQd_add
    (p₁ : InteriorPiece μ P S T A₁ a β Q₁ w₁ N Zt) (p₂ : InteriorPiece μ P S T A₂ a β Q₂ w₂ N Zt) :
    ∀ τ ∈ Ioo 0 T, ∀ x z, HasDerivAt (fun τ => (Q₁ + Q₂) τ x z)
      ((p₁.R + p₂.R) τ x z - (p₁.GiL + p₂.GiL) τ x z) τ := fun τ hτ x z => by
  refine ((p₁.hGd τ hτ x z).add (p₂.hGd τ hτ x z)).congr_deriv ?_
  simp only [Pi.add_apply]; abel

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem InteriorPiece.hRL0_add
    (p₁ : InteriorPiece μ P S T A₁ a β Q₁ w₁ N Zt) (p₂ : InteriorPiece μ P S T A₂ a β Q₂ w₂ N Zt) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∀ x y, ‖(p₁.RL + p₂.RL) t x y‖ ≤ ε := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := p₁.hRL0 (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, h₂⟩ := p₂.hRL0 (ε / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht x y => ?_⟩
  have a₁ := h₁ t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ x y
  have a₂ := h₂ t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ x y
  exact (norm_add_le _ _).trans (by linarith)

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- Columns of the summed kernels are core pairs when the core is closed under addition. -/
private theorem InteriorPiece.hQS_add
    (p₁ : InteriorPiece μ P S T A₁ a β Q₁ w₁ N Zt) (p₂ : InteriorPiece μ P S T A₂ a β Q₂ w₂ N Zt)
    (hSadd : ∀ p ∈ S, ∀ q ∈ S, p + q ∈ S) :
    ∀ τ ∈ Ioo 0 T, ∀ z v,
      (kcol (Volterra.kernelHat ((Q₁ + Q₂)) (continuousOn_kernel_add p₁.hGc p₂.hGc) τ) z v,
        kcol (Volterra.kernelHat ((p₁.GiL + p₂.GiL)) (continuousOn_kernel_add p₁.hGiLc p₂.hGiLc) τ) z v)
        ∈ S := fun τ hτ z v => by
  rw [kcol_kernelHat_add p₁.hGc p₂.hGc hτ.1, kcol_kernelHat_add p₁.hGiLc p₂.hGiLc hτ.1]
  exact hSadd _ (p₁.hGS τ hτ z v) _ (p₂.hGS τ hτ z v)

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem InteriorPiece.hRS_add
    (p₁ : InteriorPiece μ P S T A₁ a β Q₁ w₁ N Zt) (p₂ : InteriorPiece μ P S T A₂ a β Q₂ w₂ N Zt)
    (hSadd : ∀ p ∈ S, ∀ q ∈ S, p + q ∈ S) :
    ∀ τ ∈ Ioo 0 T, ∀ z v,
      (kcol (Volterra.kernelHat ((p₁.R + p₂.R)) (continuousOn_kernel_add p₁.hRc p₂.hRc) τ) z v,
        kcol (Volterra.kernelHat ((p₁.RL + p₂.RL)) (continuousOn_kernel_add p₁.hRLc p₂.hRLc) τ) z v)
        ∈ S := fun τ hτ z v => by
  rw [kcol_kernelHat_add p₁.hRc p₂.hRc hτ.1, kcol_kernelHat_add p₁.hRLc p₂.hRLc hτ.1]
  exact hSadd _ (p₁.hRS τ hτ z v) _ (p₂.hRS τ hτ z v)

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- `N` kills the summed kernels. -/
private theorem InteriorPiece.hN_add
    (p₁ : InteriorPiece μ P S T A₁ a β Q₁ w₁ N Zt) (p₂ : InteriorPiece μ P S T A₂ a β Q₂ w₂ N Zt) :
    (∀ τ, 0 < τ → ∀ x z, (N x).comp ((Q₁ + Q₂) τ x z) = 0) ∧
      (∀ τ, 0 < τ → ∀ x z, (N x).comp ((p₁.R + p₂.R) τ x z) = 0) :=
  ⟨fun τ hτ x z => by
      simp only [Pi.add_apply, ContinuousLinearMap.comp_add, (p₁.hN τ hτ x z).1, (p₂.hN τ hτ x z).1,
        add_zero],
    fun τ hτ x z => by
      simp only [Pi.add_apply, ContinuousLinearMap.comp_add, (p₁.hN τ hτ x z).2, (p₂.hN τ hτ x z).2,
        add_zero]⟩

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- **The `hR′R` cross term of the sum vanishes**: `R′ = transposeKernel(RT₁ + RT₂)` lives on the
transition zone in its second variable, where both residuals vanish. -/
private theorem InteriorPiece.hR'R_add [FiniteDimensional ℝ V] (hP : FibreTransport.PosPairing P)
    (p₁ : InteriorPiece μ P S T A₁ a β Q₁ w₁ N Zt) (p₂ : InteriorPiece μ P S T A₂ a β Q₂ w₂ N Zt)
    (τ t : ℝ) (x y : X) :
    ∫ z, (FibreTransport.transposeKernel hP ((p₁.RT + p₂.RT)) τ x z).comp
      ((p₁.R + p₂.R) t z y) ∂μ = 0 := by
  refine integral_comp_eq_zero_of_zone μ (Zt := Zt) (fun τ x z hz => ?_) (fun t z hz y => ?_) τ t x y
  · simp only [FibreTransport.transposeKernel, Pi.add_apply, p₁.hRTZ τ z hz x, p₂.hRTZ τ z hz x,
      add_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, map_zero]
  · simp only [Pi.add_apply, p₁.hRZ t z hz y, p₂.hRZ t z hz y, add_zero]

end LeviHeat

namespace LeviHeat
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))}
  {T A₁ A₂ a β : ℝ} {N : X → V →L[ℝ] V} {Zt : Set X}
  {Q₁ Q₂ : ℝ → X → X → V →L[ℝ] V} {w₁ w₂ : X → ℝ}

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] in
/-- The sum of compatible geometric pieces has the actual Levi core hypotheses.
The pairing, smooth core and annihilator are shared; the initial weights sum to one. -/
theorem InteriorPiece.coreHyp_add
    (p₁ : InteriorPiece μ P S T A₁ a β Q₁ w₁ N Zt)
    (p₂ : InteriorPiece μ P S T A₂ a β Q₂ w₂ N Zt)
    (hP : FibreTransport.PosPairing P)
    (hT : 0 < T) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (ha : 0 < a) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hw : ∀ y, w₁ y + w₂ y = 1)
    (hSadd : ∀ p ∈ S, ∀ q ∈ S, p + q ∈ S)
    (hsep : ∀ v : X →ᵇ V, (∀ x, N x (v x) = 0) →
      (∀ p ∈ S, ∫ x, P x (v x) (p.1 x) ∂μ = 0) → v = 0) :
    CoreHyp μ (p₁.parametrixHyp_add p₂ hT hA₁ hA₂ ha hβ0 hβ1) P
      (p₁.GiL + p₂.GiL) (FibreTransport.transposeKernel hP (p₁.RT + p₂.RT))
      (p₁.RL + p₂.RL) S 0 where
  hP := hP.cont
  hPs := hP.symm
  hQLc := continuousOn_kernel_add p₁.hGiLc p₂.hGiLc
  hR'c := FibreTransport.continuousOn_transposeKernel hP (continuousOn_kernel_add p₁.hRTc p₂.hRTc)
  hRLc := continuousOn_kernel_add p₁.hRLc p₂.hRLc
  hA' := le_rfl
  hR'R := by
    intro τ hτ t ht x y
    rw [InteriorPiece.hR'R_add hP p₁ p₂ τ t x y,norm_zero,zero_mul]
  hRL0 := p₁.hRL0_add p₂
  hSt := fun p hp => p₁.weakHeatTest_add p₂ hP.cont hw hp
  hQS := p₁.hQS_add p₂ hSadd
  hRS := p₁.hRS_add p₂ hSadd
  hQd := p₁.hQd_add p₂
  hy := fun p hp => InteriorPiece.hy_add hP p₁ p₂ hp
  hsep := ⟨N,(p₁.hN_add p₂).1,(p₁.hN_add p₂).2,hsep⟩

end LeviHeat
end IndexTheory
