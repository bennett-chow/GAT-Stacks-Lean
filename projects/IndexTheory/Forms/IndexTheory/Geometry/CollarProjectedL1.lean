import IndexTheory.Geometry.CollarProjectedNorm
import IndexTheory.Geometry.CollarProjectedContinuity
import IndexTheory.Geometry.CollarColumnBound34
import IndexTheory.Geometry.CollarColumnBoundMinus

/-! # Two-sided integral bounds for projected collar kernels -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M} {o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Euclidean4) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "volM" => riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g
local notation "Fibre" => Whitney.FormFibre4 WM.n

private theorem projected_row_bound {K S : Set M} (hK : IsCompact K)
    {F G : M → ℝ} (hF : ∀ x, |F x| ≤ 1)
    (hFS : ∀ x ∈ K, F x ≠ 0 → x ∈ S)
    {κ : ℝ → M → M → Fibre →L[ℝ] Fibre}
    {Pr : M → Fibre →L[ℝ] Fibre} (hPr : Continuous Pr)
    (hκ : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ContinuousOn (fun p : M × M => (F p.1 * G p.2) • κ t p.1 p.2) (K ×ˢ K))
    (hrow : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ S,
      ∫ y, |K.indicator G y| * ‖κ t x y‖ ∂volM ≤ A * t ^ (-(3 / 4 : ℝ))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ K,
      ∫ y in K, ‖(F x * G y) • (κ t x y).comp (Pr y)‖ ∂volM ≤ A * t ^ (-(3 / 4 : ℝ)) := by
  have : IsFiniteMeasureOnCompacts volM := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hPr.continuousOn
  obtain ⟨A, hA, hrow⟩ := hrow
  refine ⟨max B 0 * A, mul_nonneg (le_max_right _ _) hA, fun t ht ht1 x hx => ?_⟩
  by_cases hFx : F x = 0
  · simp only [hFx, zero_mul, zero_smul, norm_zero, integral_zero]
    positivity
  have hi : IntegrableOn (fun y => ‖(F x * G y) • κ t x y‖) K volM :=
    ((hκ t ht ht1).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hx,hy⟩)).norm.integrableOn_compact hK
  have hcomp : ∀ y ∈ K, ‖(F x * G y) • (κ t x y).comp (Pr y)‖ ≤
      max B 0 * ‖(F x * G y) • κ t x y‖ := by
    intro y hy
    calc ‖(F x * G y) • (κ t x y).comp (Pr y)‖ = ‖((F x * G y) • κ t x y).comp (Pr y)‖ := rfl
      _ ≤ ‖(F x * G y) • κ t x y‖ * ‖Pr y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(F x * G y) • κ t x y‖ * max B 0 :=
        mul_le_mul_of_nonneg_left ((hB y hy).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max B 0 * ‖(F x * G y) • κ t x y‖ := mul_comm _ _
  have heq : (∫ y in K, ‖(F x * G y) • κ t x y‖ ∂volM) =
      |F x| * ∫ y, |K.indicator G y| * ‖κ t x y‖ ∂volM := by
    have hfun : (fun y => |K.indicator G y| * ‖κ t x y‖) =
        K.indicator (fun y => |G y| * ‖κ t x y‖) := by
      funext y
      by_cases hy : y ∈ K <;> simp only [indicator, hy, ↓reduceIte, abs_zero, zero_mul]
    rw [hfun, integral_indicator hK.measurableSet]
    simp_rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    exact integral_const_mul _ _
  have hraw : (∫ y in K, ‖(F x * G y) • κ t x y‖ ∂volM) ≤ A * t ^ (-(3 / 4 : ℝ)) := by
    rw [heq]
    calc |F x| * (∫ y, |K.indicator G y| * ‖κ t x y‖ ∂volM) ≤
        |F x| * (A * t ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hrow t ht ht1 x (hFS x hx hFx)) (abs_nonneg _)
      _ ≤ A * t ^ (-(3 / 4 : ℝ)) := mul_le_of_le_one_left (by positivity) (hF x)
  calc (∫ y in K, ‖(F x * G y) • (κ t x y).comp (Pr y)‖ ∂volM) ≤
      ∫ y in K, max B 0 * ‖(F x * G y) • κ t x y‖ ∂volM :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hi.const_mul _) ((ae_restrict_mem hK.measurableSet).mono fun y hy => hcomp y hy)
    _ = max B 0 * ∫ y in K, ‖(F x * G y) • κ t x y‖ ∂volM := integral_const_mul _ _
    _ ≤ max B 0 * (A * t ^ (-(3 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hraw (le_max_right _ _)
    _ = (max B 0 * A) * t ^ (-(3 / 4 : ℝ)) := by ring

include hχ in
/-- The actual weighted projected plus collar kernel has uniform row and column
integral bounds of order `t^(-3/4)` on the compact domain. -/
theorem exists_integral_weighted_cylKernel4_proj_le_three_quarters
    (hc : IsometricNeckOn c h oY g o V) (hV : IsOpen V) (hVS : V ⊆ c.source)
    (hχV : tsupport χ ⊆ V) {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (hχ1 : ∀ p ∈ (univ : Set Y) ×ˢ Icc (-R / 2) 0, χ p = 1)
    {K : Set M} (hK : IsCompact K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψB : ∀ u, |ψ u| ≤ 1)
    (hϕ : ContDiff ℝ ∞ ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0)
    (hϕε : ∀ u, u < -ε → ϕ u = 0) (hϕB : ∀ u, |ϕ u| ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ K,
      (∫ y in K, ‖(neckWeight c ψ x * neckWeight c ϕ y) •
        (cylKernel4 WY WM h oY c c.symm t x y).comp (A4Geom.projPlusW WM g o y)‖ ∂volM)
          ≤ A * t ^ (-(3 / 4 : ℝ)) ∧
      (∫ y in K, ‖(neckWeight c ψ y * neckWeight c ϕ x) •
        (cylKernel4 WY WM h oY c c.symm t y x).comp (A4Geom.projPlusW WM g o x)‖ ∂volM)
          ≤ A * t ^ (-(3 / 4 : ℝ)) := by
  have : IsFiniteMeasureOnCompacts volM := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hweightB : ∀ {f : ℝ → ℝ}, (∀ u, |f u| ≤ 1) → ∀ x, |neckWeight c f x| ≤ 1 := by
    intro f hf x
    unfold neckWeight
    split_ifs
    · exact hf _
    · norm_num
  have hsupport : ∀ {f : ℝ → ℝ}, (∀ u, R / 2 < u → f u = 0) →
      (∀ u, u < -ε → f u = 0) → ∀ x ∈ K, neckWeight c f x ≠ 0 →
      x ∈ c '' ((univ : Set Y) ×ˢ Icc (-(R / 2)) 0) := by
    intro f hf0 hfε x hx hw
    have hm : x ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε) :=
      Classical.byContradiction fun hn => hw (neckWeight_eq_zero_of_not_mem c hf0 hfε hn)
    obtain ⟨p,hp,rfl⟩ := hm
    exact ⟨p,⟨mem_univ _,by linarith [hp.2.1],hKs p (hwS hp) hx hp.2.1 hp.2.2⟩,rfl⟩
  have getrow : ∀ {f k : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ u, R / 2 < u → f u = 0) →
      (∀ u, u < -ε → f u = 0) → (∀ u, |f u| ≤ 1) → ContDiff ℝ ∞ k →
      (∀ u, R / 2 < u → k u = 0) → (∀ u, u < -ε → k u = 0) → (∀ u, |k u| ≤ 1) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ K,
        (∫ y in K, ‖(neckWeight c f x * neckWeight c k y) •
          (cylKernel4 WY WM h oY c c.symm t x y).comp (A4Geom.projPlusW WM g o y)‖ ∂volM)
          ≤ A * t ^ (-(3 / 4 : ℝ)) := by
    intro f k hf hf0 hfε hfB hk hk0 hkε hkB
    apply projected_row_bound WM hK (hweightB hfB) (hsupport hf0 hfε)
      (A4Geom.continuous_projPlusW WM g o)
    · intro t ht ht1
      have hcyl := (continuousOn_cylKernel4_time WY WM h oY c c.symm
        c.open_source c.contMDiffOn c.open_target c.symm.contMDiffOn
        (fun z hz => c.toPartialEquiv.map_target hz) ht ht1).1
      have hc' := continuousOn_weighted_collarKernel c hε hwS hKs hf.continuous hf0 hfε
        hk.continuous hk0 hkε hcyl
      exact hc'.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun p hp => ⟨⟨le_rfl,ht1⟩,hp⟩)
    · apply exists_integral_cylKernel4_le_three_quarters h oY WY WM g c ⟨V,hV⟩ hVS hc.iso
        (b := R / 2) (fun p hp => hwV ⟨hp.1,by linarith [hp.2.1],hp.2.2.trans hε.le⟩)
      · intro x
        by_cases hx : x ∈ K <;> simp only [indicator,hx,↓reduceIte,abs_zero,zero_le_one]
        exact hweightB hkB x
      · intro x hx
        have hxK : x ∈ K := by
          by_contra hn
          exact hx (by simp only [indicator,hn,↓reduceIte])
        apply hsupport hk0 hkε x hxK
        simpa only [indicator,hxK,↓reduceIte] using hx
  obtain ⟨A, hA, hrow⟩ := getrow hψ hψ0 hψε hψB hϕ hϕ0 hϕε hϕB
  obtain ⟨B, hB, hswap⟩ := getrow hϕ hϕ0 hϕε hϕB hψ hψ0 hψε hψB
  obtain ⟨C, hC, hnorm⟩ := exists_norm_weighted_cylKernel4_proj_le_swap WY WM
    (hχ := hχ) hc hχV hwS hwV hχ1 hK hKs hψ hψ0 hψε hϕ hϕ0 hϕε
  refine ⟨max A (C * B), hA.trans (le_max_left _ _), fun t ht ht1 x hx => ⟨?_,?_⟩⟩
  · exact (hrow t ht ht1 x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hi := ((continuousOn_weighted_cylKernel4_proj WY WM (h := h) (oY := oY) (g := g) (o := o) hε hwS hKs
        hϕ.continuous hϕ0 hϕε hψ.continuous hψ0 hψε ht ht1).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (fun y hy => ⟨⟨le_rfl,ht1⟩,hx,hy⟩)).norm.integrableOn_compact (μ := volM) hK
    calc (∫ y in K, ‖(neckWeight c ψ y * neckWeight c ϕ x) •
          (cylKernel4 WY WM h oY c c.symm t y x).comp (A4Geom.projPlusW WM g o x)‖ ∂volM) ≤
        ∫ y in K, C * ‖(neckWeight c ϕ x * neckWeight c ψ y) •
          (cylKernel4 WY WM h oY c c.symm t x y).comp (A4Geom.projPlusW WM g o y)‖ ∂volM :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hi.const_mul C) ((ae_restrict_mem hK.measurableSet).mono fun y hy => hnorm t ht ht1 y hy x hx)
      _ = C * ∫ y in K, ‖(neckWeight c ϕ x * neckWeight c ψ y) •
          (cylKernel4 WY WM h oY c c.symm t x y).comp (A4Geom.projPlusW WM g o y)‖ ∂volM := integral_const_mul _ _
      _ ≤ C * (B * t ^ (-(3 / 4 : ℝ))) := mul_le_mul_of_nonneg_left (hswap t ht ht1 x hx) hC
      _ = (C * B) * t ^ (-(3 / 4 : ℝ)) := by ring
      _ ≤ max A (C * B) * t ^ (-(3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

include hχ in
/-- The actual weighted projected minus collar kernel has uniform row and column
integral bounds of order `t^(-3/4)` on the compact domain. -/
theorem exists_integral_weighted_cylKernel4Minus_proj_le_three_quarters
    (hc : IsometricNeckOn c h oY g o V) (hV : IsOpen V) (hVS : V ⊆ c.source)
    (hχV : tsupport χ ⊆ V) {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (hχ1 : ∀ p ∈ (univ : Set Y) ×ˢ Icc (-R / 2) 0, χ p = 1)
    {K : Set M} (hK : IsCompact K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψB : ∀ u, |ψ u| ≤ 1)
    (hϕ : ContDiff ℝ ∞ ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0)
    (hϕε : ∀ u, u < -ε → ϕ u = 0) (hϕB : ∀ u, |ϕ u| ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ K,
      (∫ y in K, ‖(neckWeight c ψ x * neckWeight c ϕ y) •
        (cylKernel4Minus WY WM h oY c c.symm t x y).comp (A4Geom.projMinusW WM g o y)‖ ∂volM)
          ≤ A * t ^ (-(3 / 4 : ℝ)) ∧
      (∫ y in K, ‖(neckWeight c ψ y * neckWeight c ϕ x) •
        (cylKernel4Minus WY WM h oY c c.symm t y x).comp (A4Geom.projMinusW WM g o x)‖ ∂volM)
          ≤ A * t ^ (-(3 / 4 : ℝ)) := by
  have : IsFiniteMeasureOnCompacts volM := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hweightB : ∀ {f : ℝ → ℝ}, (∀ u, |f u| ≤ 1) → ∀ x, |neckWeight c f x| ≤ 1 := by
    intro f hf x
    unfold neckWeight
    split_ifs
    · exact hf _
    · norm_num
  have hsupport : ∀ {f : ℝ → ℝ}, (∀ u, R / 2 < u → f u = 0) →
      (∀ u, u < -ε → f u = 0) → ∀ x ∈ K, neckWeight c f x ≠ 0 →
      x ∈ c '' ((univ : Set Y) ×ˢ Icc (-(R / 2)) 0) := by
    intro f hf0 hfε x hx hw
    have hm : x ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε) :=
      Classical.byContradiction fun hn => hw (neckWeight_eq_zero_of_not_mem c hf0 hfε hn)
    obtain ⟨p,hp,rfl⟩ := hm
    exact ⟨p,⟨mem_univ _,by linarith [hp.2.1],hKs p (hwS hp) hx hp.2.1 hp.2.2⟩,rfl⟩
  have getrow : ∀ {f k : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ u, R / 2 < u → f u = 0) →
      (∀ u, u < -ε → f u = 0) → (∀ u, |f u| ≤ 1) → ContDiff ℝ ∞ k →
      (∀ u, R / 2 < u → k u = 0) → (∀ u, u < -ε → k u = 0) → (∀ u, |k u| ≤ 1) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ K,
        (∫ y in K, ‖(neckWeight c f x * neckWeight c k y) •
          (cylKernel4Minus WY WM h oY c c.symm t x y).comp (A4Geom.projMinusW WM g o y)‖ ∂volM)
          ≤ A * t ^ (-(3 / 4 : ℝ)) := by
    intro f k hf hf0 hfε hfB hk hk0 hkε hkB
    apply projected_row_bound WM hK (hweightB hfB) (hsupport hf0 hfε)
      (A4Geom.continuous_projMinusW WM g o)
    · intro t ht ht1
      have hcyl := (continuousOn_cylKernel4Minus_time WY WM h oY c c.symm
        c.open_source c.contMDiffOn c.open_target c.symm.contMDiffOn
        (fun z hz => c.toPartialEquiv.map_target hz) ht ht1).1
      have hc' := continuousOn_weighted_collarKernel c hε hwS hKs hf.continuous hf0 hfε
        hk.continuous hk0 hkε hcyl
      exact hc'.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun p hp => ⟨⟨le_rfl,ht1⟩,hp⟩)
    · apply exists_integral_cylKernel4Minus_le_34 h oY WY WM g c ⟨V,hV⟩ hVS hc.iso
        (b := R / 2) (fun p hp => hwV ⟨hp.1,by linarith [hp.2.1],hp.2.2.trans hε.le⟩)
      · intro x
        by_cases hx : x ∈ K <;> simp only [indicator,hx,↓reduceIte,abs_zero,zero_le_one]
        exact hweightB hkB x
      · intro x hx
        have hxK : x ∈ K := by
          by_contra hn
          exact hx (by simp only [indicator,hn,↓reduceIte])
        apply hsupport hk0 hkε x hxK
        simpa only [indicator,hxK,↓reduceIte] using hx
  obtain ⟨A, hA, hrow⟩ := getrow hψ hψ0 hψε hψB hϕ hϕ0 hϕε hϕB
  obtain ⟨B, hB, hswap⟩ := getrow hϕ hϕ0 hϕε hϕB hψ hψ0 hψε hψB
  obtain ⟨C, hC, hnorm⟩ := exists_norm_weighted_cylKernel4Minus_proj_le_swap WY WM
    (hχ := hχ) hc hχV hwS hwV hχ1 hK hKs hψ hψ0 hψε hϕ hϕ0 hϕε
  refine ⟨max A (C * B), hA.trans (le_max_left _ _), fun t ht ht1 x hx => ⟨?_,?_⟩⟩
  · exact (hrow t ht ht1 x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hi := ((continuousOn_weighted_cylKernel4Minus_proj WY WM (h := h) (oY := oY) (g := g) (o := o) hε hwS hKs
        hϕ.continuous hϕ0 hϕε hψ.continuous hψ0 hψε ht ht1).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (fun y hy => ⟨⟨le_rfl,ht1⟩,hx,hy⟩)).norm.integrableOn_compact (μ := volM) hK
    calc (∫ y in K, ‖(neckWeight c ψ y * neckWeight c ϕ x) •
          (cylKernel4Minus WY WM h oY c c.symm t y x).comp (A4Geom.projMinusW WM g o x)‖ ∂volM) ≤
        ∫ y in K, C * ‖(neckWeight c ϕ x * neckWeight c ψ y) •
          (cylKernel4Minus WY WM h oY c c.symm t x y).comp (A4Geom.projMinusW WM g o y)‖ ∂volM :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hi.const_mul C) ((ae_restrict_mem hK.measurableSet).mono fun y hy => hnorm t ht ht1 y hy x hx)
      _ = C * ∫ y in K, ‖(neckWeight c ϕ x * neckWeight c ψ y) •
          (cylKernel4Minus WY WM h oY c c.symm t x y).comp (A4Geom.projMinusW WM g o y)‖ ∂volM := integral_const_mul _ _
      _ ≤ C * (B * t ^ (-(3 / 4 : ℝ))) := mul_le_mul_of_nonneg_left (hswap t ht ht1 x hx) hC
      _ = (C * B) * t ^ (-(3 / 4 : ℝ)) := by ring
      _ ≤ max A (C * B) * t ^ (-(3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end IndexTheory.Collar
