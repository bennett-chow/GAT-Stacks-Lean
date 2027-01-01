import IndexTheory.Geometry.SignatureDiracCompactTests

/-! # Green symmetry for the squared signature operator with interior support -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μ" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g

/-- The squared signature operator is symmetric against a compactly supported
smooth test on a possibly noncompact manifold. -/
theorem integral_dirac_sq_symmetric_of_compactSupport (Φ Ψ : FormsM)
    {F : Set M} (hF : IsCompact F) (hΨ : TupleVanishesOn Ψ Fᶜ) :
    (∫ x, tupleInnerAt g x (((signatureComplex4 g o).dirac) (((signatureComplex4 g o).dirac) Φ)) Ψ ∂μ) =
      ∫ x, tupleInnerAt g x Φ (((signatureComplex4 g o).dirac) (((signatureComplex4 g o).dirac) Ψ)) ∂μ := by
  calc
    _ = ∫ x, tupleInnerAt g x (((signatureComplex4 g o).dirac) Φ) (((signatureComplex4 g o).dirac) Ψ) ∂μ :=
      integral_dirac_symmetric_of_compactSupport g o (((signatureComplex4 g o).dirac) Φ) Ψ hF hΨ
    _ = ∫ x, tupleInnerAt g x Φ (((signatureComplex4 g o).dirac) (((signatureComplex4 g o).dirac) Ψ)) ∂μ :=
      integral_dirac_symmetric_of_compactSupport g o Φ (((signatureComplex4 g o).dirac) Ψ) hF
        (hΨ.dirac g o hF.isClosed.isOpen_compl)

/-- Restricting both integrals to a set containing the compact support preserves
Green symmetry. No spectral boundary assumption on the other tuple is needed. -/
theorem setIntegral_dirac_sq_symmetric_of_compactSupport (Φ Ψ : FormsM)
    {F K : Set M} (hF : IsCompact F) (hFK : F ⊆ K) (hΨ : TupleVanishesOn Ψ Fᶜ) :
    (∫ x in K, tupleInnerAt g x (((signatureComplex4 g o).dirac) (((signatureComplex4 g o).dirac) Φ)) Ψ ∂μ) =
      ∫ x in K, tupleInnerAt g x Φ (((signatureComplex4 g o).dirac) (((signatureComplex4 g o).dirac) Ψ)) ∂μ := by
  have hDD := (hΨ.dirac g o hF.isClosed.isOpen_compl).dirac g o hF.isClosed.isOpen_compl
  have hz (A B : FormsM) (hB : TupleVanishesOn B Fᶜ) (x : M) (hx : x ∉ K) :
      tupleInnerAt g x A B = 0 := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := hB x (fun hxf => hx (hFK hxf))
    simp only [tupleInnerAt, h0, h1, h2, h3, h4,
      metricExteriorInnerAt_symm g x _ 0, metricExteriorInnerAt_zero_left, add_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hz _ _ hΨ),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz _ _ hDD)]
  exact integral_dirac_sq_symmetric_of_compactSupport g o Φ Ψ hF hΨ

end IndexTheory
