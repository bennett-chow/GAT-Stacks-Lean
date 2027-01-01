import IndexTheory.Geometry.WhitneyChiralProjection
import IndexTheory.Geometry.CollarColumnRealization

/-! # Diagonal traces of actual chiral collar heat kernels -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Collar
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric (𝓡 4) M} {o : ManifoldOrientation (𝓡 4) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞}
  {V : Set (Y × ℝ)}
private local instance projectedTraceDegreeFinite (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance projectedTraceFinite (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

/-- The diagonal trace of the actual weighted plus collar kernel is unchanged
by its canonical input chirality projection. -/
theorem trace_weighted_cylKernel4_comp_projPlusW (hc : IsometricNeckOn c h oY g o V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y : Y} {u : ℝ} (hu : 0 ≤ u) {x : M} (hx : c.symm x = (y,-u)) (hxK : x ∈ K) :
    LinearMap.trace ℝ (Whitney.FormFibre4 WM.n)
      (((neckWeight c ψ x) • cylKernel4 WY WM h oY c c.symm t x x).comp
        (A4Geom.projPlusW WM g o x)).toLinearMap =
    LinearMap.trace ℝ (Whitney.FormFibre4 WM.n)
      ((neckWeight c ψ x) • cylKernel4 WY WM h oY c c.symm t x x).toLinearMap := by
  have he : (A4Geom.projPlusW WM g o x).comp
      ((neckWeight c ψ x) • cylKernel4 WY WM h oY c c.symm t x x) =
      (neckWeight c ψ x) • cylKernel4 WY WM h oY c c.symm t x x := by
    apply ContinuousLinearMap.ext
    intro b
    obtain ⟨F, hF, hval⟩ := exists_formVec4_cylColumn WY WM hc hwS hwV hKs
      hψ hψ0 hψε ht ht1 hu hx b
    change A4Geom.projPlusW WM g o x
      ((neckWeight c ψ x) • cylKernel4 WY WM h oY c c.symm t x x b) = _
    rw [← hval x hxK, projPlusW_formVec4 WM g o hF]
    exact hval x hxK
  calc
    _ = LinearMap.trace ℝ (Whitney.FormFibre4 WM.n)
        ((A4Geom.projPlusW WM g o x).comp
          ((neckWeight c ψ x) • cylKernel4 WY WM h oY c c.symm t x x)).toLinearMap :=
      LinearMap.trace_comp_comm' (A4Geom.projPlusW WM g o x).toLinearMap
        ((neckWeight c ψ x) • cylKernel4 WY WM h oY c c.symm t x x).toLinearMap
    _ = _ := congrArg (fun A : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n =>
      LinearMap.trace ℝ _ A.toLinearMap) he

/-- The diagonal trace of the actual weighted minus collar kernel is unchanged
by its canonical input chirality projection. -/
theorem trace_weighted_cylKernel4Minus_comp_projMinusW (hc : IsometricNeckOn c h oY g o V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y : Y} {u : ℝ} (hu : 0 ≤ u) {x : M} (hx : c.symm x = (y,-u)) (hxK : x ∈ K) :
    LinearMap.trace ℝ (Whitney.FormFibre4 WM.n)
      (((neckWeight c ψ x) • cylKernel4Minus WY WM h oY c c.symm t x x).comp
        (A4Geom.projMinusW WM g o x)).toLinearMap =
    LinearMap.trace ℝ (Whitney.FormFibre4 WM.n)
      ((neckWeight c ψ x) • cylKernel4Minus WY WM h oY c c.symm t x x).toLinearMap := by
  have he : (A4Geom.projMinusW WM g o x).comp
      ((neckWeight c ψ x) • cylKernel4Minus WY WM h oY c c.symm t x x) =
      (neckWeight c ψ x) • cylKernel4Minus WY WM h oY c c.symm t x x := by
    apply ContinuousLinearMap.ext
    intro b
    obtain ⟨F, hF, hval⟩ := exists_formVec4_cylColumnMinus WY WM hc hwS hwV hKs
      hψ hψ0 hψε ht ht1 hu hx b
    change A4Geom.projMinusW WM g o x
      ((neckWeight c ψ x) • cylKernel4Minus WY WM h oY c c.symm t x x b) = _
    rw [← hval x hxK, projMinusW_formVec4 WM g o hF]
    exact hval x hxK
  calc
    _ = LinearMap.trace ℝ (Whitney.FormFibre4 WM.n)
        ((A4Geom.projMinusW WM g o x).comp
          ((neckWeight c ψ x) • cylKernel4Minus WY WM h oY c c.symm t x x)).toLinearMap :=
      LinearMap.trace_comp_comm' (A4Geom.projMinusW WM g o x).toLinearMap
        ((neckWeight c ψ x) • cylKernel4Minus WY WM h oY c c.symm t x x).toLinearMap
    _ = _ := congrArg (fun A : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n =>
      LinearMap.trace ℝ _ A.toLinearMap) he

end IndexTheory.Collar
