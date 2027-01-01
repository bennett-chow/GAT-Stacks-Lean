import IndexTheory.Geometry.UnitTangentNormalization
import IndexTheory.Topology.CylinderSlices

/-! # A fixed-base homotopy between positively paired tangent fields -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.MetricUnitTangent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {P : Type*} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P]
local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem affine_ne_zero (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) (hvw : 0 < g.inner x v w)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (1-t) • v + t • w ≠ 0 := by
  have hw : w ≠ 0 := by intro h; simp [h] at hvw
  have hww := g.pos x w hw
  intro he
  have hz : (1-t) * g.inner x v w + t * g.inner x w w = 0 := by
    have h := congrArg (fun z => g.inner x z w) he
    simpa only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,
      smul_eq_mul,map_zero,_root_.zero_apply] using h
  have h1 := mul_nonneg (sub_nonneg.mpr ht.2) hvw.le
  have h2 := mul_nonneg ht.1 hww.le
  by_cases ht0 : t = 0
  · simp [ht0] at hz
    exact hvw.ne' hz
  · have hpos := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hww
    linarith

/-- Normalize the actual affine interpolation of two smooth fields with positive
metric pairing. It stays nonzero on the entire closed cylinder, including both
ends, and remains over the original base map throughout. -/
def affineCylinder
    (C : Topology.SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ,ℝ)) (n+1)
      (univ ×ˢ Icc (0:ℝ) 1 : Set (P × ℝ)))
    (g : SmoothRiemannianMetric I M) (q : C^∞⟮𝓡 n, P; I, M⟯)
    (V W : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff (𝓡 n) I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hW : ContMDiff (𝓡 n) I.tangent ∞ (fun p => (⟨q p,W p⟩ : TangentBundle I M)))
    (hpair : ∀ p, 0 < g.inner (q p) (V p) (W p)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    C^∞⟮𝓡∂ (n+1), ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (P × ℝ)); SModel, MetricUnitTangent g⟯ := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let f : C^∞⟮𝓡∂ (n+1), ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (P × ℝ)); 𝓡 n, P⟯ :=
    ⟨fun p => p.val.1,contMDiff_fst.comp C.contMDiff_subtype_val⟩
  let t : C^∞⟮𝓡∂ (n+1), ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (P × ℝ)); ℝ⟯ :=
    ⟨fun p => p.val.2,contMDiff_snd.comp C.contMDiff_subtype_val⟩
  exact normalizeAlong g (q.comp f)
    (fun p => (1-t p) • V (f p) + t p • W (f p))
    (((contMDiff_const.sub t.contMDiff).smul_bundle (hV.comp f.contMDiff)).add_bundle
      (t.contMDiff.smul_bundle (hW.comp f.contMDiff)))
    (fun p => affine_ne_zero g _ _ _ (hpair (f p)) p.property.2)

omit [IsManifold (𝓡 n) ∞ P] in
@[simp]
theorem base_affineCylinder
    (C : Topology.SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ,ℝ)) (n+1)
      (univ ×ˢ Icc (0:ℝ) 1 : Set (P × ℝ)))
    (g : SmoothRiemannianMetric I M) (q : C^∞⟮𝓡 n, P; I, M⟯)
    (V W : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff (𝓡 n) I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hW : ContMDiff (𝓡 n) I.tangent ∞ (fun p => (⟨q p,W p⟩ : TangentBundle I M)))
    (hpair : ∀ p, 0 < g.inner (q p) (V p) (W p))
    (p : ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (P × ℝ))) :
    base (affineCylinder C g q V W hV hW hpair p) = q p.val.1 := rfl

omit [IsManifold (𝓡 n) ∞ P] in
/-- The actual endpoint is the normalization of the original endpoint field. -/
theorem affineCylinder_zero
    (C : Topology.SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ,ℝ)) (n+1)
      (univ ×ˢ Icc (0:ℝ) 1 : Set (P × ℝ)))
    (g : SmoothRiemannianMetric I M) (q : C^∞⟮𝓡 n, P; I, M⟯)
    (V W : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff (𝓡 n) I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hW : ContMDiff (𝓡 n) I.tangent ∞ (fun p => (⟨q p,W p⟩ : TangentBundle I M)))
    (hpair : ∀ p, 0 < g.inner (q p) (V p) (W p)) :
    let _ := C.toChartedSpace
    affineCylinder C g q V W hV hW hpair ∘ C.cylinderSlice 0 (by simp) =
      normalizeAlong g q V hV (fun p hv => by simpa [hv] using hpair p) := by
  let _ := C.toChartedSpace
  funext p
  apply Subtype.ext
  change (⟨q p,(Real.sqrt (g.inner (q p)
    ((1-(0:ℝ)) • V p + (0:ℝ) • W p)
    ((1-(0:ℝ)) • V p + (0:ℝ) • W p)))⁻¹ •
      ((1-(0:ℝ)) • V p + (0:ℝ) • W p)⟩ : TangentBundle I M) =
    ⟨q p,(Real.sqrt (g.inner (q p) (V p) (V p)))⁻¹ • V p⟩
  simp

omit [IsManifold (𝓡 n) ∞ P] in
/-- The actual endpoint is the normalization of the original endpoint field. -/
theorem affineCylinder_one
    (C : Topology.SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ,ℝ)) (n+1)
      (univ ×ˢ Icc (0:ℝ) 1 : Set (P × ℝ)))
    (g : SmoothRiemannianMetric I M) (q : C^∞⟮𝓡 n, P; I, M⟯)
    (V W : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff (𝓡 n) I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hW : ContMDiff (𝓡 n) I.tangent ∞ (fun p => (⟨q p,W p⟩ : TangentBundle I M)))
    (hpair : ∀ p, 0 < g.inner (q p) (V p) (W p)) :
    let _ := C.toChartedSpace
    affineCylinder C g q V W hV hW hpair ∘ C.cylinderSlice 1 (by simp) =
      normalizeAlong g q W hW (fun p hv => by simpa [hv] using hpair p) := by
  let _ := C.toChartedSpace
  funext p
  apply Subtype.ext
  change (⟨q p,(Real.sqrt (g.inner (q p)
    ((1-(1:ℝ)) • V p + (1:ℝ) • W p)
    ((1-(1:ℝ)) • V p + (1:ℝ) • W p)))⁻¹ •
      ((1-(1:ℝ)) • V p + (1:ℝ) • W p)⟩ : TangentBundle I M) =
    ⟨q p,(Real.sqrt (g.inner (q p) (W p) (W p)))⁻¹ • W p⟩
  simp

end DifferentialGeometry.MetricUnitTangent
