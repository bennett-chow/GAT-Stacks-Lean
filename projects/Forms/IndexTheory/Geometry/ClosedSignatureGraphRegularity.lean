import IndexTheory.Geometry.ClosedSignatureGraphWeak
import IndexTheory.Geometry.SignatureDiracSquare
import IndexTheory.EllReg.WeakHodgeLap

/-! # Interior regularity of the zero fibre of the closed squared-signature graph -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace IndexTheory.Collar
variable {M : Type} {Y : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y, 0) = 1)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
local notation "μK" => Measure.comap (Subtype.val : K → M) μM


omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace K] in
private theorem continuousOn_zeroExtension (u : K →ᵇ Whitney.FormFibre4 W.n) :
    ContinuousOn (fun x => if hx : x ∈ K then u ⟨x, hx⟩ else 0) (_root_.interior K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (u.continuous.comp (continuous_inclusion interior_subset)).congr
    (fun y => by simp [Set.inclusion, interior_subset y.2])

omit [T2Space M] [SigmaCompactSpace M] in
private theorem formCovec_zero (k : ℕ) (x : M) : W.formCovec g k 0 x = 0 := by
  ext β
  exact metricExteriorInnerAt_zero_left g x (W.ρ k x β)

include hε hsrc hside hfr hχ hχ1 hc hχV in
private theorem smooth_graphClosure_degree0
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u, 0) ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 0]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, W.ρ 0 x (Whitney.FormFibre4.pr₀
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin 0]→L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] ℝ))) (_root_.interior K) := by
  apply EllReg.contMDiffOn_weakHodgeLap0 g o isOpen_interior
  · exact EllReg.continuousOn_whitneyRho W 0
      (Whitney.FormFibre4.pr₀.continuous.comp_continuousOn (continuousOn_zeroExtension W K u))
  · intro ψ _ hψK
    have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
    let Ψ : FormsM := (ψ, 0, 0, 0, 0)
    have hΨ : TupleVanishesOn Ψ (closure {x | ψ x ≠ 0})ᶜ := by
      intro x hx
      have hz : ψ x = 0 := by
        by_contra hn
        exact hx (subset_closure hn)
      exact ⟨hz, rfl, rfl, rfl, rfl⟩
    have hb : ∀ y, c (y, 0) ∉ closure {x | ψ x ≠ 0} := by
      intro y hy
      have hf : c (y, 0) ∈ frontier K := by
        rw [frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr]
        exact mem_range_self y
      exact hf.2 (hψK hy)
    have hw := integral_fibrePair_dirac_sq_eq_zero_of_mem_graphClosure W K g o h oY c
      hε hsrc hside hfr χ hχ hχ1 hc hχV u hu Ψ isClosed_closure hΨ hb
    rw [dirac_dirac_apply] at hw
    simp only [Ψ, map_zero] at hw
    convert hw using 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [fibrePair4, formCovec_zero, ContinuousLinearMap.zero_comp,
      add_zero, ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply]
    exact metricExteriorInnerAt_symm g x _ _

include hε hsrc hside hfr hχ hχ1 hc hχV in
private theorem smooth_graphClosure_degree1
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u, 0) ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, W.ρ 1 x (Whitney.FormFibre4.pr₁
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ))) (_root_.interior K) := by
  apply EllReg.contMDiffOn_weakHodgeLap1 g o isOpen_interior
  · exact EllReg.continuousOn_whitneyRho W 1
      (Whitney.FormFibre4.pr₁.continuous.comp_continuousOn (continuousOn_zeroExtension W K u))
  · intro ψ _ hψK
    have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
    let Ψ : FormsM := (0, ψ, 0, 0, 0)
    have hΨ : TupleVanishesOn Ψ (closure {x | ψ x ≠ 0})ᶜ := by
      intro x hx
      have hz : ψ x = 0 := by
        by_contra hn
        exact hx (subset_closure hn)
      exact ⟨rfl, hz, rfl, rfl, rfl⟩
    have hb : ∀ y, c (y, 0) ∉ closure {x | ψ x ≠ 0} := by
      intro y hy
      have hf : c (y, 0) ∈ frontier K := by
        rw [frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr]
        exact mem_range_self y
      exact hf.2 (hψK hy)
    have hw := integral_fibrePair_dirac_sq_eq_zero_of_mem_graphClosure W K g o h oY c
      hε hsrc hside hfr χ hχ hχ1 hc hχV u hu Ψ isClosed_closure hΨ hb
    rw [dirac_dirac_apply] at hw
    simp only [Ψ, map_zero] at hw
    convert hw using 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [fibrePair4, formCovec_zero, ContinuousLinearMap.zero_comp,
      zero_add, add_zero, ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply]
    exact metricExteriorInnerAt_symm g x _ _

include hε hsrc hside hfr hχ hχ1 hc hχV in
private theorem smooth_graphClosure_degree2
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u, 0) ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, W.ρ 2 x (Whitney.FormFibre4.pr₂
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ))) (_root_.interior K) := by
  apply EllReg.contMDiffOn_weakHodgeLap2 g o isOpen_interior
  · exact EllReg.continuousOn_whitneyRho W 2
      (Whitney.FormFibre4.pr₂.continuous.comp_continuousOn (continuousOn_zeroExtension W K u))
  · intro ψ _ hψK
    have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
    let Ψ : FormsM := (0, 0, ψ, 0, 0)
    have hΨ : TupleVanishesOn Ψ (closure {x | ψ x ≠ 0})ᶜ := by
      intro x hx
      have hz : ψ x = 0 := by
        by_contra hn
        exact hx (subset_closure hn)
      exact ⟨rfl, rfl, hz, rfl, rfl⟩
    have hb : ∀ y, c (y, 0) ∉ closure {x | ψ x ≠ 0} := by
      intro y hy
      have hf : c (y, 0) ∈ frontier K := by
        rw [frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr]
        exact mem_range_self y
      exact hf.2 (hψK hy)
    have hw := integral_fibrePair_dirac_sq_eq_zero_of_mem_graphClosure W K g o h oY c
      hε hsrc hside hfr χ hχ hχ1 hc hχV u hu Ψ isClosed_closure hΨ hb
    rw [dirac_dirac_apply] at hw
    simp only [Ψ, map_zero] at hw
    convert hw using 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [fibrePair4, formCovec_zero, ContinuousLinearMap.zero_comp,
      zero_add, add_zero, ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply]
    exact metricExteriorInnerAt_symm g x _ _

include hε hsrc hside hfr hχ hχ1 hc hχV in
private theorem smooth_graphClosure_degree3
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u, 0) ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 3]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, W.ρ 3 x (Whitney.FormFibre4.pr₃
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin 3]→L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 4) x [⋀^Fin 3]→L[ℝ] ℝ))) (_root_.interior K) := by
  apply EllReg.contMDiffOn_weakHodgeLap3 g o isOpen_interior
  · exact EllReg.continuousOn_whitneyRho W 3
      (Whitney.FormFibre4.pr₃.continuous.comp_continuousOn (continuousOn_zeroExtension W K u))
  · intro ψ _ hψK
    have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
    let Ψ : FormsM := (0, 0, 0, ψ, 0)
    have hΨ : TupleVanishesOn Ψ (closure {x | ψ x ≠ 0})ᶜ := by
      intro x hx
      have hz : ψ x = 0 := by
        by_contra hn
        exact hx (subset_closure hn)
      exact ⟨rfl, rfl, rfl, hz, rfl⟩
    have hb : ∀ y, c (y, 0) ∉ closure {x | ψ x ≠ 0} := by
      intro y hy
      have hf : c (y, 0) ∈ frontier K := by
        rw [frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr]
        exact mem_range_self y
      exact hf.2 (hψK hy)
    have hw := integral_fibrePair_dirac_sq_eq_zero_of_mem_graphClosure W K g o h oY c
      hε hsrc hside hfr χ hχ hχ1 hc hχV u hu Ψ isClosed_closure hΨ hb
    rw [dirac_dirac_apply] at hw
    simp only [Ψ, map_zero] at hw
    convert hw using 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [fibrePair4, formCovec_zero, ContinuousLinearMap.zero_comp,
      zero_add, add_zero, ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply]
    exact metricExteriorInnerAt_symm g x _ _

include hε hsrc hside hfr hχ hχ1 hc hχV in
private theorem smooth_graphClosure_degree4
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u, 0) ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, W.ρ 4 x (fibrePr₄
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ))) (_root_.interior K) := by
  apply EllReg.contMDiffOn_weakHodgeLap4 g o isOpen_interior
  · exact EllReg.continuousOn_whitneyRho W 4
      (fibrePr₄.continuous.comp_continuousOn (continuousOn_zeroExtension W K u))
  · intro ψ _ hψK
    have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
    let Ψ : FormsM := (0, 0, 0, 0, ψ)
    have hΨ : TupleVanishesOn Ψ (closure {x | ψ x ≠ 0})ᶜ := by
      intro x hx
      have hz : ψ x = 0 := by
        by_contra hn
        exact hx (subset_closure hn)
      exact ⟨rfl, rfl, rfl, rfl, hz⟩
    have hb : ∀ y, c (y, 0) ∉ closure {x | ψ x ≠ 0} := by
      intro y hy
      have hf : c (y, 0) ∈ frontier K := by
        rw [frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr]
        exact mem_range_self y
      exact hf.2 (hψK hy)
    have hw := integral_fibrePair_dirac_sq_eq_zero_of_mem_graphClosure W K g o h oY c
      hε hsrc hside hfr χ hχ hχ1 hc hχV u hu Ψ isClosed_closure hΨ hb
    rw [dirac_dirac_apply] at hw
    simp only [Ψ, map_zero] at hw
    convert hw using 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [fibrePair4, formCovec_zero, ContinuousLinearMap.zero_comp,
      zero_add, add_zero, ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply]
    exact metricExteriorInnerAt_symm g x _ _

include hε hsrc hside hfr hχ hχ1 hc hχV in
/-- Every degree of the Whitney reconstruction of a vector in the zero fibre of the closed
squared-signature graph is smooth throughout the actual interior of the compact domain. -/
theorem contMDiffOn_of_mem_squaredSignatureGraphClosure
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u, 0) ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 0]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, W.ρ 0 x (Whitney.FormFibre4.pr₀
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin 0]→L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] ℝ))) (_root_.interior K) ∧
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, W.ρ 1 x (Whitney.FormFibre4.pr₁
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ))) (_root_.interior K) ∧
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, W.ρ 2 x (Whitney.FormFibre4.pr₂
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ))) (_root_.interior K) ∧
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 3]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, W.ρ 3 x (Whitney.FormFibre4.pr₃
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin 3]→L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 4) x [⋀^Fin 3]→L[ℝ] ℝ))) (_root_.interior K) ∧
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, W.ρ 4 x (fibrePr₄
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ))) (_root_.interior K) := by
  exact ⟨smooth_graphClosure_degree0 W K g o h oY c hε hsrc hside hfr χ hχ hχ1 hc hχV u hu,
    smooth_graphClosure_degree1 W K g o h oY c hε hsrc hside hfr χ hχ hχ1 hc hχV u hu,
    smooth_graphClosure_degree2 W K g o h oY c hε hsrc hside hfr χ hχ hχ1 hc hχV u hu,
    smooth_graphClosure_degree3 W K g o h oY c hε hsrc hside hfr χ hχ hχ1 hc hχV u hu,
    smooth_graphClosure_degree4 W K g o h oY c hε hsrc hside hfr χ hχ hχ1 hc hχV u hu⟩

end IndexTheory.Collar
