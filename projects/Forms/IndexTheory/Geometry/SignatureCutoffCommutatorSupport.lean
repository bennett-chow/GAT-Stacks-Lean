import IndexTheory.Geometry.SignatureTupleCutoff

/-! # Local support of the squared-Dirac cutoff commutator -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M]
variable (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

/-- The actual cutoff commutator vanishes on every open region where the scalar
cutoff is constant. Thus its support is confined to the transition region. -/
theorem signatureCutoffCommutator_vanishes_of_eq_const
    (ψ : M → ℝ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) (Φ : FormsM)
    {O : Set M} (hO : IsOpen O) {a : ℝ} (ha : ∀ x ∈ O, ψ x = a) :
    TupleVanishesOn
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        (signatureTupleCutoff ψ hψ Φ)) - signatureTupleCutoff ψ hψ
          ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ))) O := by
  have hv : TupleVanishesOn (signatureTupleCutoff ψ hψ Φ - a • Φ) O := by
    intro x hx
    simp only [signatureTupleCutoff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, DifferentialForm.sub_apply, DifferentialForm.smul_apply,
      Weyl.formCutoff_apply, ha x hx]
    have hz (k : ℕ) (u : TangentSpace (𝓡 4) x [⋀^Fin k]→L[ℝ] ℝ) :
        a • u + (-1 : ℝ) • a • u = 0 := by
      ext v
      change a * u v + (-1 : ℝ) * (a * u v) = 0
      ring
    exact ⟨hz 0 _,hz 1 _,hz 2 _,hz 3 _,hz 4 _⟩
  have hd := (hv.dirac g o hO).dirac g o hO
  simp only [map_sub, map_smul] at hd
  intro x hx
  simpa only [signatureTupleCutoff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, DifferentialForm.sub_apply, DifferentialForm.smul_apply,
    Weyl.formCutoff_apply, ha x hx] using hd x hx

end IndexTheory
