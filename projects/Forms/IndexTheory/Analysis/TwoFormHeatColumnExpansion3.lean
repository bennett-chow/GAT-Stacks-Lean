import IndexTheory.Analysis.RadialHeatColumnExpansion
import IndexTheory.Analysis.TwoFormHeatColumnRemainder3
import IndexTheory.Analysis.GaussianColumnInitialLimit3

/-!
# Diagonal column expansion of the two-form heat kernel on closed three-manifolds

The Gaussian column built from the radial heat coefficients approximates the heat column of the
three-dimensional two-form Hodge Laplacian: at every point `p` and for `0 < t ≤ 1`,
`|K_t(p, p) a - (4πt)^{-3/2} Σ_{j ≤ 6} t^j U_j a(p)| ≤ A t`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section PortGaussianColumnEvolution
open Bundle Manifold DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology BigOperators

namespace Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth function of time alone is jointly smooth in time and space. -/
private theorem contMDiffAt_comp_fst_GaussianColumnEvolution {φ : ℝ → ℝ} {z : ℝ × M} (hφ : ContDiffAt ℝ ∞ φ z.1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × M => φ w.1) z :=
  hφ.contMDiffAt.comp z contMDiffAt_fst

/-- The Gaussian weight is jointly smooth on positive times. -/
private theorem contMDiffOn_gaussianWeight_GaussianColumnEvolution (d : ℝ) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => (4 * Real.pi * z.1) ^ (-d / 2) * Real.exp (-e z.2 / (2 * z.1)))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set M)) := by
  intro z hz
  have hz1 : (0 : ℝ) < z.1 := hz.1
  have hpow : ContDiffAt ℝ ∞ (fun s : ℝ => (4 * Real.pi * s) ^ (-d / 2)) z.1 :=
    (contDiffAt_const.mul contDiffAt_id).rpow_const_of_ne
      (mul_pos (mul_pos four_pos Real.pi_pos) hz1).ne'
  have hinv : ContDiffAt ℝ ∞ (fun s : ℝ => (2 * s)⁻¹) z.1 :=
    (contDiffAt_const.mul contDiffAt_id).inv (mul_pos two_pos hz1).ne'
  have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × M => e w.2) z :=
    he.contMDiffAt.comp z contMDiffAt_snd
  have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun w : ℝ × M => -e w.2 / (2 * w.1)) z := by
    have h := hsnd.neg.mul (contMDiffAt_comp_fst_GaussianColumnEvolution (I := I) (M := M) hinv)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    exact div_eq_mul_inv _ _
  exact ((contMDiffAt_comp_fst_GaussianColumnEvolution hpow).mul
    (Real.contDiff_exp.contMDiff.contMDiffAt.comp z harg)).contMDiffWithinAt

/-- The first-order factor of the Gaussian time derivative is jointly smooth on positive
times. -/
private theorem contMDiffOn_gaussianLogDeriv_GaussianColumnEvolution (d : ℝ) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => e z.2 / (2 * z.1 ^ 2) - d / (2 * z.1))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set M)) := by
  intro z hz
  have hz1 : (0 : ℝ) < z.1 := hz.1
  have hinv2 : ContDiffAt ℝ ∞ (fun s : ℝ => (2 * s ^ 2)⁻¹) z.1 :=
    (contDiffAt_const.mul (contDiffAt_id.pow 2)).inv (mul_pos two_pos (pow_pos hz1 2)).ne'
  have hinv : ContDiffAt ℝ ∞ (fun s : ℝ => d / (2 * s)) z.1 :=
    contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (mul_pos two_pos hz1).ne'
  have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × M => e w.2) z :=
    he.contMDiffAt.comp z contMDiffAt_snd
  have h := (hsnd.mul (contMDiffAt_comp_fst_GaussianColumnEvolution (I := I) (M := M) hinv2)).sub
    (contMDiffAt_comp_fst_GaussianColumnEvolution (I := I) (M := M) hinv)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).contMDiffWithinAt
  change e w.2 / (2 * w.1 ^ 2) - d / (2 * w.1) = e w.2 * (2 * w.1 ^ 2)⁻¹ - d / (2 * w.1)
  rw [div_eq_mul_inv]

variable [IsManifold I ∞ M] {m : ℕ}

/-- A time-polynomial combination of global smooth forms is jointly smooth. -/
private theorem contMDiff_formPolynomial_GaussianColumnEvolution (β : ℕ → DifferentialForm I M m) (N : ℕ)
    (c : ℕ → ℝ → ℝ) (hc : ∀ k, ContDiff ℝ ∞ (c k)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, ∑ k ∈ Finset.range (N + 1), c k z.1 • β k z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) :=
  ContMDiff.sum_bundle (b := fun z : ℝ × M => z.2)
    (V := fun x : M => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (u := fun k (z : ℝ × M) => c k z.1 • β k z.2) contMDiff_snd (Finset.range (N + 1))
    (fun k _ => ContMDiff.smul_bundle
      (fun _ => contMDiffAt_comp_fst_GaussianColumnEvolution (I := I) (M := M) (hc k).contDiffAt)
      ((β k).contMDiff.comp contMDiff_snd))

/-- The global Gaussian column `(4πs)^(-d/2) exp(-e/(2s)) Σ_{k ≤ N} s^k β_k` as a smooth
form, for every real time `s`. -/
def gaussianColumnForm3 (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M m) (N : ℕ) (s : ℝ) : DifferentialForm I M m :=
  ⟨fun y => bundleGaussianPolynomial d e (fun j y => β j y) N s y,
    fun _ => contMDiffAt_bundleGaussianPolynomial d e (fun j y => β j y) N s he.contMDiffAt
      (fun j _ => (β j).contMDiff.contMDiffAt)⟩

/-- The global Gaussian column is pointwise the bundle Gaussian polynomial. -/
theorem gaussianColumnForm_apply3 (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M m) (N : ℕ) (s : ℝ) (y : M) :
    gaussianColumnForm3 d e he β N s y =
      bundleGaussianPolynomial d e (fun j y => β j y) N s y := rfl

/-- The pointwise time derivative of the global Gaussian column as a smooth form, for
every real time `s`. -/
def gaussianColumnDerivForm3 (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M m) (N : ℕ) (s : ℝ) : DifferentialForm I M m :=
  ⟨fun y => ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e y / (2 * s))) •
      ((e y / (2 * s ^ 2) - d / (2 * s)) •
          (∑ k ∈ Finset.range (N + 1), s ^ k • β k y) +
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β k y),
    fun q => by
      have hw : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun y => (4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e y / (2 * s))) q :=
        contMDiffAt_const.mul (Real.contDiff_exp.contMDiff.contMDiffAt.comp q
          (he.contMDiffAt.neg.div_const (2 * s)))
      have hq : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun y => e y / (2 * s ^ 2) - d / (2 * s)) q :=
        (he.contMDiffAt.div_const (2 * s ^ 2)).sub contMDiffAt_const
      exact hw.smul_section ((hq.smul_section (ContMDiffAt.sum_section fun k _ =>
        contMDiffAt_const.smul_section (β k).contMDiff.contMDiffAt)).add_section
        (ContMDiffAt.sum_section fun k _ =>
          contMDiffAt_const.smul_section (β k).contMDiff.contMDiffAt))⟩

/-- The explicit pointwise formula of the time derivative of the Gaussian column. -/
theorem gaussianColumnDerivForm_apply3 (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M m) (N : ℕ) (s : ℝ) (y : M) :
    gaussianColumnDerivForm3 d e he β N s y =
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e y / (2 * s))) •
        ((e y / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • β k y) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β k y) := rfl

/-- The column has the stated pointwise time derivative at every positive time. -/
theorem hasDerivAt_gaussianColumnForm3 (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M m) (N : ℕ) {s : ℝ} (hs : 0 < s) (y : M) :
    HasDerivAt (fun r => gaussianColumnForm3 d e he β N r y)
      (gaussianColumnDerivForm3 d e he β N s y) s :=
  hasDerivAt_bundleGaussianPolynomial d e (fun j y => β j y) N y hs

/-- The global Gaussian column is jointly smooth on positive times. -/
theorem contMDiffOn_gaussianColumnForm3 (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M m) (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, gaussianColumnForm3 d e he β N z.1 z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set M)) :=
  (contMDiffOn_gaussianWeight_GaussianColumnEvolution d he).smul_bundle
    (contMDiff_formPolynomial_GaussianColumnEvolution β N (fun k s => s ^ k) (fun k => contDiff_id.pow k)).contMDiffOn

/-- The time derivative of the global Gaussian column is jointly smooth on positive times. -/
theorem contMDiffOn_gaussianColumnDerivForm3 (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M m) (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, gaussianColumnDerivForm3 d e he β N z.1 z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set M)) :=
  (contMDiffOn_gaussianWeight_GaussianColumnEvolution d he).smul_bundle
    (((contMDiffOn_gaussianLogDeriv_GaussianColumnEvolution d he).smul_bundle
      (contMDiff_formPolynomial_GaussianColumnEvolution β N (fun k s => s ^ k)
        (fun k => contDiff_id.pow k)).contMDiffOn).add_bundle
      (contMDiff_formPolynomial_GaussianColumnEvolution β N (fun k s => (k : ℝ) * s ^ (k - 1))
        (fun k => contDiff_const.mul (contDiff_id.pow (k - 1)))).contMDiffOn)

section L2

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- The L² class of the Gaussian column is differentiable at every positive time, with
derivative the L² class of the pointwise time derivative. -/
theorem hasDerivAt_smoothFormToAlternatingL2_gaussianColumnForm3
    (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M m) (N : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => smoothFormToAlternatingL2 g m (gaussianColumnForm3 d e he β N r))
      (smoothFormToAlternatingL2 g m (gaussianColumnDerivForm3 d e he β N s)) s :=
  hasDerivAt_smoothFormToAlternatingL2_of_contMDiffOn g (gaussianColumnForm3 d e he β N)
    (gaussianColumnDerivForm3 d e he β N) isOpen_Ioi
    (contMDiffOn_gaussianColumnDerivForm3 d e he β N)
    (fun _ hr y => hasDerivAt_gaussianColumnForm3 d e he β N hr y) hs

/-- The L² class of the Gaussian column is continuous on positive times. -/
theorem continuousOn_smoothFormToAlternatingL2_gaussianColumnForm3
    (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M m) (N : ℕ) :
    ContinuousOn (fun s => smoothFormToAlternatingL2 g m (gaussianColumnForm3 d e he β N s))
      (Set.Ioi 0) :=
  continuousOn_smoothFormToAlternatingL2_of_contMDiffOn g (gaussianColumnForm3 d e he β N)
    isOpen_Ioi (contMDiffOn_gaussianColumnForm3 d e he β N)

/-- The L² class of the time derivative of the Gaussian column is continuous on positive
times. -/
theorem continuousOn_smoothFormToAlternatingL2_gaussianColumnDerivForm3
    (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M m) (N : ℕ) :
    ContinuousOn
      (fun s => smoothFormToAlternatingL2 g m (gaussianColumnDerivForm3 d e he β N s))
      (Set.Ioi 0) :=
  continuousOn_smoothFormToAlternatingL2_of_contMDiffOn g (gaussianColumnDerivForm3 d e he β N)
    isOpen_Ioi (contMDiffOn_gaussianColumnDerivForm3 d e he β N)

end L2

section TwoForm

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The Hodge Laplacian preserves joint smoothness of a parameter family of smooth
two-forms on an open parameter-and-point domain. -/
theorem contMDiffOn_metricHodgeLaplacianTwoForm_partial3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {U : Set (P × M)} (hU : IsOpen U) {σ : P → DifferentialForm I M 2}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : P × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : P × M => (⟨z.2, metricHodgeLaplacian3Two g o (σ z.1) z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  have h1 := contMDiffOn_iterate_rawBundleConnLap_sub_partial g ((LeviCivita g).alternating 2)
    inferInstance (metricTwoFormCurvaturePotential g)
    (metricTwoFormCurvaturePotential g).contMDiff hU (σ := fun p x => σ p x) hσ 1
  have h2 := (contMDiffOn_const (c := (-1 : ℝ))).smul_bundle h1
  refine h2.congr fun z _ => ?_
  refine congrArg (fun v => (⟨z.2, v⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
    (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) ?_
  rw [metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub3 g o (σ z.1) z.2,
    neg_one_smul]
  rfl

/-- Every power of a shifted Hodge Laplacian `Δ + c` preserves joint smoothness of a
parameter family of smooth two-forms on an open parameter-and-point domain. -/
theorem contMDiffOn_metricHodgeLaplacianTwoForm_add_smul_pow_partial3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : ℝ)
    {U : Set (P × M)} (hU : IsOpen U) {σ : P → DifferentialForm I M 2}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : P × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U) (j : ℕ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : P × M => (⟨z.2, (((metricHodgeLaplacian3Two g o +
          c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j)
            (σ z.1)) z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  induction j with
  | zero => exact hσ
  | succ j ih =>
    have hΔ := contMDiffOn_metricHodgeLaplacianTwoForm_partial3 g o hU
      (σ := fun p => ((metricHodgeLaplacian3Two g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j)
          (σ p)) ih
    have hc := (contMDiffOn_const (c := c)).smul_bundle ih
    refine (hΔ.add_bundle hc).congr fun z _ => ?_
    refine congrArg (fun v => (⟨z.2, v⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) ?_
    rw [pow_succ', Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, DifferentialForm.add_apply, DifferentialForm.smul_apply]

/-- The forcing `F s = P' s + Δ (P s)` of the Hodge heat equation for the Gaussian column
of two-forms. -/
def gaussianColumnResidualForm3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M 2) (N : ℕ) (s : ℝ) : DifferentialForm I M 2 :=
  gaussianColumnDerivForm3 d e he β N s +
    metricHodgeLaplacian3Two g o (gaussianColumnForm3 d e he β N s)

/-- The forcing of the Gaussian column is jointly smooth on positive times. -/
theorem contMDiffOn_gaussianColumnResidualForm3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M 2) (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, gaussianColumnResidualForm3 g o d e he β N z.1 z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set M)) :=
  (contMDiffOn_gaussianColumnDerivForm3 d e he β N).add_bundle
    (contMDiffOn_metricHodgeLaplacianTwoForm_partial3 g o (isOpen_Ioi.prod isOpen_univ)
      (σ := gaussianColumnForm3 d e he β N) (contMDiffOn_gaussianColumnForm3 d e he β N))

omit [T2Space M] in
/-- The forcing of the Gaussian column is pointwise the time derivative plus the Hodge
Laplacian of the column. -/
theorem gaussianColumnResidualForm_apply3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M 2) (N : ℕ) (s : ℝ) (y : M) :
    gaussianColumnResidualForm3 g o d e he β N s y =
      gaussianColumnDerivForm3 d e he β N s y +
        metricHodgeLaplacian3Two g o (gaussianColumnForm3 d e he β N s) y := rfl

/-- At positive times the forcing of the Gaussian column is pointwise the heat residual of
the bundle Gaussian polynomial for the connection Laplacian with curvature potential. -/
theorem gaussianColumnResidualForm_apply_eq_heatResidual3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M 2) (N : ℕ) {s : ℝ} (hs : 0 < s) (y : M) :
    gaussianColumnResidualForm3 g o d e he β N s y =
      deriv (fun r => bundleGaussianPolynomial d e (fun j y => β j y) N r y) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial d e (fun j y => β j y) N s) y -
          metricTwoFormCurvaturePotential g y
            (bundleGaussianPolynomial d e (fun j y => β j y) N s y)) := by
  have hd := (hasDerivAt_gaussianColumnForm3 d e he β N hs y).deriv
  have hb := metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub3 g o
    (gaussianColumnForm3 d e he β N s) y
  rw [gaussianColumnResidualForm_apply3, hb, ← sub_eq_add_neg, ← hd]
  rfl

/-- Powers of a shifted Hodge Laplacian applied to the Gaussian column are jointly smooth
on positive times. -/
theorem contMDiffOn_shiftedHodge_pow_gaussianColumnForm3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (c : ℝ) (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N j : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (((metricHodgeLaplacian3Two g o +
          c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j)
            (gaussianColumnForm3 d e he β N z.1)) z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set M)) :=
  contMDiffOn_metricHodgeLaplacianTwoForm_add_smul_pow_partial3 g o c
    (isOpen_Ioi.prod isOpen_univ) (contMDiffOn_gaussianColumnForm3 d e he β N) j

/-- Powers of a shifted Hodge Laplacian applied to the forcing of the Gaussian column are
jointly smooth on positive times. -/
theorem contMDiffOn_shiftedHodge_pow_gaussianColumnResidualForm3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : ℝ) (d : ℝ)
    (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2)
    (N j : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (((metricHodgeLaplacian3Two g o +
          c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j)
            (gaussianColumnResidualForm3 g o d e he β N z.1)) z.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set M)) :=
  contMDiffOn_metricHodgeLaplacianTwoForm_add_smul_pow_partial3 g o c
    (isOpen_Ioi.prod isOpen_univ) (contMDiffOn_gaussianColumnResidualForm3 g o d e he β N) j

variable [CompactSpace M]

/-- **Strong L² equation.** The L² class of the Gaussian column solves the Hodge heat
equation with forcing the L² class of `gaussianColumnResidualForm3`, at every positive
time. -/
theorem hasDerivAt_smoothFormToAlternatingL2_gaussianColumnForm_sub_hodge3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => smoothFormToAlternatingL2 g 2 (gaussianColumnForm3 d e he β N r))
      (smoothFormToAlternatingL2 g 2 (gaussianColumnResidualForm3 g o d e he β N s) -
        smoothFormToAlternatingL2 g 2
          (metricHodgeLaplacian3Two g o (gaussianColumnForm3 d e he β N s))) s := by
  have h := hasDerivAt_smoothFormToAlternatingL2_gaussianColumnForm3 g d e he β N hs
  have hF : smoothFormToAlternatingL2 g 2 (gaussianColumnResidualForm3 g o d e he β N s) -
      smoothFormToAlternatingL2 g 2
        (metricHodgeLaplacian3Two g o (gaussianColumnForm3 d e he β N s)) =
      smoothFormToAlternatingL2 g 2 (gaussianColumnDerivForm3 d e he β N s) := by
    rw [gaussianColumnResidualForm3, map_add, add_sub_cancel_right]
  rw [hF]
  exact h

/-- Powers of a shifted Hodge Laplacian applied to a jointly smooth time-dependent
two-form give a continuous curve in the actual alternating L² space. -/
theorem continuousOn_smoothFormToAlternatingL2_metricHodgeLaplacianTwoForm_add_smul_pow3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : ℝ)
    (σ : ℝ → DifferentialForm I M 2) {J : Set ℝ} (hJ : IsOpen J)
    (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (J ×ˢ Set.univ)) (j : ℕ) :
    ContinuousOn (fun s => smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacian3Two g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j)
          (σ s))) J :=
  continuousOn_smoothFormToAlternatingL2_of_contMDiffOn g
    (fun s => ((metricHodgeLaplacian3Two g o +
      c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j) (σ s))
    hJ (contMDiffOn_metricHodgeLaplacianTwoForm_add_smul_pow_partial3 g o c
      (hJ.prod isOpen_univ) hσ j)

/-- Powers of a shifted Hodge Laplacian applied to the Gaussian column are L²-continuous
on positive times. -/
theorem continuousOn_smoothFormToAlternatingL2_shiftedHodge_pow_gaussianColumnForm3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : ℝ) (d : ℝ)
    (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2)
    (N j : ℕ) :
    ContinuousOn (fun s => smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacian3Two g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j)
          (gaussianColumnForm3 d e he β N s))) (Set.Ioi 0) :=
  continuousOn_smoothFormToAlternatingL2_metricHodgeLaplacianTwoForm_add_smul_pow3 g o c
    (gaussianColumnForm3 d e he β N) isOpen_Ioi (contMDiffOn_gaussianColumnForm3 d e he β N) j

/-- Powers of a shifted Hodge Laplacian applied to the forcing of the Gaussian column are
L²-continuous on positive times. -/
theorem continuousOn_smoothFormToAlternatingL2_shiftedHodge_pow_gaussianColumnResidualForm3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : ℝ) (d : ℝ)
    (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2)
    (N j : ℕ) :
    ContinuousOn (fun s => smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacian3Two g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j)
          (gaussianColumnResidualForm3 g o d e he β N s))) (Set.Ioi 0) :=
  continuousOn_smoothFormToAlternatingL2_metricHodgeLaplacianTwoForm_add_smul_pow3 g o c
    (gaussianColumnResidualForm3 g o d e he β N) isOpen_Ioi
    (contMDiffOn_gaussianColumnResidualForm3 g o d e he β N) j

/-- The L² class of the forcing of the Gaussian column is continuous on positive times. -/
theorem continuousOn_smoothFormToAlternatingL2_gaussianColumnResidualForm3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (d : ℝ)
    (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ) :
    ContinuousOn (fun s => smoothFormToAlternatingL2 g 2
      (gaussianColumnResidualForm3 g o d e he β N s)) (Set.Ioi 0) :=
  continuousOn_smoothFormToAlternatingL2_of_contMDiffOn g
    (gaussianColumnResidualForm3 g o d e he β N) isOpen_Ioi
    (contMDiffOn_gaussianColumnResidualForm3 g o d e he β N)

/-- **Terminal regularity.** The fourth-order shifted Hodge image of the Gaussian column
is L²-continuous from the left at every positive time: the terminal hypothesis of the
column remainder engine. -/
theorem continuousWithinAt_smoothFormToAlternatingL2_shiftedHodge_sq_gaussianColumnForm3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (d : ℝ)
    (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ)
    {t : ℝ} (ht : 0 < t) :
    ContinuousWithinAt (fun s => smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacian3Two g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (gaussianColumnForm3 d e he β N s))) (Set.Iic t) t :=
  ((continuousOn_smoothFormToAlternatingL2_shiftedHodge_pow_gaussianColumnForm3 g o
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) d e he β N 2).continuousAt
      (isOpen_Ioi.mem_nhds ht)).continuousWithinAt

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- **Column remainder bound for Gaussian columns.** The pointwise Duhamel remainder bound
of the column engine holds for every global Gaussian column: its strong L² equation and
its terminal regularity are automatic, so only the two bounds on the forcing
`gaussianColumnResidualForm3` and the initial limit at the point remain as hypotheses. -/
theorem exists_twoFormHeat_gaussianColumn_remainder_bound3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (d : ℝ) (e : M → ℝ)
      (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ)
      (t : ℝ), 0 < t → t ≤ 1 →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2
        (gaussianColumnResidualForm3 g o d e he β N s)‖ ≤ A * s ^ 2) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (gaussianColumnResidualForm3 g o d e he β N s))‖ ≤ A) →
      ∀ (x : M) (k : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      Filter.Tendsto (fun ε => if h : 0 < t - ε then
          smoothTwoFormHeatSemigroup3 g o (t - ε) h
            (smoothFormToAlternatingL2 g 2 (gaussianColumnForm3 d e he β N ε)) x
          else 0) (𝓝[>] 0) (𝓝 k) →
      (Geometry.Curvature.twoFormMetricData g x).inner (k - gaussianColumnForm3 d e he β N t x)
        (k - gaussianColumnForm3 d e he β N t x) ≤ (C * A * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_twoFormHeat_column_remainder_bound3 g o
  refine ⟨C, hC, fun A hA d e he β N t ht ht1 hF hΛF x k hk => ?_⟩
  exact h A hA (gaussianColumnForm3 d e he β N) (gaussianColumnResidualForm3 g o d e he β N)
    t ht ht1
    (fun s hs =>
      hasDerivAt_smoothFormToAlternatingL2_gaussianColumnForm_sub_hodge3 g o d e he β N hs.1)
    hF hΛF
    (continuousWithinAt_smoothFormToAlternatingL2_shiftedHodge_sq_gaussianColumnForm3
      g o d e he β N ht)
    x k hk

end TwoForm

end Analysis

end PortGaussianColumnEvolution


section PortGaussianColumnResidualL2
open Bundle Manifold DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] {m : ℕ}

/-- At a positive time the derivative form of the Gaussian column is the time derivative
of the bundle Gaussian polynomial in the fixed fibre. -/
theorem gaussianColumnDerivForm_apply_eq_deriv3 (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M m) (N : ℕ) {s : ℝ}
    (hs : 0 < s) (q : M) :
    gaussianColumnDerivForm3 d e he β N s q =
      deriv (fun r => bundleGaussianPolynomial d e (fun j y => β j y) N r q) s :=
  (hasDerivAt_gaussianColumnForm3 d e he β N hs q).deriv.symm

section Pairing

variable [FiniteDimensional ℝ E]

/-- The exterior metric does not see a sign `(-1)^j`. -/
private theorem metricExteriorInnerAt_neg_one_pow_smul_GaussianColumnResidualL2 {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M) (j : ℕ)
    (v : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x ((-1 : ℝ) ^ j • v) ((-1 : ℝ) ^ j • v) =
      metricExteriorInnerAt g x v v := by
  rw [metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm,
    metricExteriorInnerAt_smul_left, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

end Pairing

section TwoForm

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The forcing is the raw residual.** Pointwise, the forcing of the Gaussian column is
the time derivative of the column minus the pointwise heat operator
`rawBundleConnLap - K` applied to the raw section of the column. -/
theorem gaussianColumnResidualForm_apply_eq_raw3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M 2) (N : ℕ) (s : ℝ) (q : M) :
    gaussianColumnResidualForm3 g o d e he β N s q =
      gaussianColumnDerivForm3 d e he β N s q -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (fun y => gaussianColumnForm3 d e he β N s y) q -
          metricTwoFormCurvaturePotential g q (gaussianColumnForm3 d e he β N s q)) := by
  rw [gaussianColumnResidualForm3, DifferentialForm.add_apply,
    metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub3, ← sub_eq_add_neg]

/-- **The forcing is the raw residual, function form.** The raw section of the forcing of
the Gaussian column is the raw residual of the pointwise heat operator. -/
theorem gaussianColumnResidualForm_coe_eq_raw3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M 2) (N : ℕ) (s : ℝ) :
    (fun y => gaussianColumnResidualForm3 g o d e he β N s y) =
      fun q => gaussianColumnDerivForm3 d e he β N s q -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (fun y => gaussianColumnForm3 d e he β N s y) q -
          metricTwoFormCurvaturePotential g q (gaussianColumnForm3 d e he β N s q)) :=
  funext fun q => gaussianColumnResidualForm_apply_eq_raw3 g o d e he β N s q

/-- **The forcing is the heat residual, function form.** At a positive time the raw section
of the forcing of the Gaussian column is exactly the left-hand side of the geometric
residual identities of the bundle Gaussian polynomial (function form of
`gaussianColumnResidualForm_apply_eq_heatResidual3`). -/
theorem gaussianColumnResidualForm_coe_eq_heatResidual3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ) {s : ℝ}
    (hs : 0 < s) :
    (fun y => gaussianColumnResidualForm3 g o d e he β N s y) =
      fun q => deriv (fun r => bundleGaussianPolynomial d e (fun j y => β j y) N r q) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial d e (fun j y => β j y) N s) q -
          metricTwoFormCurvaturePotential g q
            (bundleGaussianPolynomial d e (fun j y => β j y) N s q)) :=
  funext fun q => by
    have h := gaussianColumnResidualForm_apply_eq_raw3 g o d e he β N s q
    rw [gaussianColumnDerivForm_apply_eq_deriv3 d e he β N hs q] at h
    exact h

/-- Expansion of the square of a shifted endomorphism. -/
private theorem shifted_sq_apply_GaussianColumnResidualL2 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (c : ℝ) (v : V) :
    ((T + c • (LinearMap.id : V →ₗ[ℝ] V)) ^ 2) v =
      (T ^ 2) v + (2 * c) • T v + c ^ 2 • v := by
  simp only [pow_two, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul]
  module

/-- Triangle inequality for a three-term combination with a common bound. -/
private theorem norm_shifted_sq_le_GaussianColumnResidualL2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c B : ℝ} (hc : 0 ≤ c) {a b w : V} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖a + (2 * c) • b + c ^ 2 • w‖ ≤ (1 + c) ^ 2 * B := by
  have h2c : (0 : ℝ) ≤ 2 * c := mul_nonneg zero_le_two hc
  calc ‖a + (2 * c) • b + c ^ 2 • w‖ ≤ ‖a‖ + ‖(2 * c) • b‖ + ‖c ^ 2 • w‖ := norm_add₃_le
    _ = ‖a‖ + 2 * c * ‖b‖ + c ^ 2 * ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h2c, Real.norm_of_nonneg (sq_nonneg c)]
    _ ≤ B + 2 * c * B + c ^ 2 * B :=
      add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left hb h2c))
        (mul_le_mul_of_nonneg_left hw (sq_nonneg c))
    _ = (1 + c) ^ 2 * B := by ring

variable [CompactSpace M]

/-- **Shifted powers.** A pointwise exterior-metric bound for the `j`-th iterate of the
shifted pointwise operator `σ ↦ c σ - (rawBundleConnLap σ - K σ)` on the raw section `ρ`
of a smooth two-form `α` bounds the L² class of `(Δ + c)^j α`. -/
theorem smoothFormToAlternatingL2_shiftedHodge_pow_norm_sq_le_of_pointwise3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : ℝ) (j : ℕ)
    (α : DifferentialForm I M 2) (ρ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hρ : ∀ x, α x = ρ x) (C : ℝ)
    (hC : ∀ x, metricExteriorInnerAt g x
        (((fun σ y => c • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[j]) ρ x)
        (((fun σ y => c • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[j]) ρ x) ≤ C) :
    ‖smoothFormToAlternatingL2 g 2 (((metricHodgeLaplacian3Two g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j) α)‖ ^ 2 ≤
      2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * C := by
  obtain rfl : (fun y => α y) = ρ := funext hρ
  have h := smoothFormToAlternatingL2_norm_sq_le_of_pointwise g
    (((metricHodgeLaplacian3Two g o +
      c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j) α) C
    (fun x => by
      rw [metricHodgeLaplacianTwoForm_add_smul_pow_apply3 g o c j α x]
      exact hC x)
  rw [Nat.factorial_two, Nat.cast_ofNat] at h
  exact h

/-- **Unshifted powers.** A pointwise exterior-metric bound for the `j`-th iterate of the
pointwise heat operator `rawBundleConnLap - K` on the raw section `ρ` of a smooth two-form
`α` bounds the L² class of `Δ^j α`. -/
theorem smoothFormToAlternatingL2_hodge_pow_norm_sq_le_of_pointwise3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (j : ℕ)
    (α : DifferentialForm I M 2) (ρ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hρ : ∀ x, α x = ρ x) (C : ℝ)
    (hC : ∀ x, metricExteriorInnerAt g x
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y))^[j]) ρ x)
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y))^[j]) ρ x) ≤ C) :
    ‖smoothFormToAlternatingL2 g 2 ((metricHodgeLaplacian3Two g o ^ j) α)‖ ^ 2 ≤
      2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * C := by
  obtain rfl : (fun y => α y) = ρ := funext hρ
  have h := smoothFormToAlternatingL2_norm_sq_le_of_pointwise g
    ((metricHodgeLaplacian3Two g o ^ j) α) C
    (fun x => by
      rw [metricHodgeLaplacianTwoForm_pow_apply3 g o j α x,
        metricExteriorInnerAt_neg_one_pow_smul_GaussianColumnResidualL2]
      exact hC x)
  rw [Nat.factorial_two, Nat.cast_ofNat] at h
  exact h

/-- **Second shifted power from the unshifted iterates.** If the first three iterates of
the pointwise heat operator `rawBundleConnLap - K` on the raw section `ρ` of a smooth
two-form `α` are pointwise bounded by `C` in the exterior metric, then the L² class of
`(Δ + c)² α` is bounded by `(1 + c)² √(2 vol(M) C)`, for every shift `c ≥ 0`. -/
theorem smoothFormToAlternatingL2_shiftedHodge_sq_norm_le_of_pointwise_iterates3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) {c : ℝ} (hc : 0 ≤ c)
    (α : DifferentialForm I M 2) (ρ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hρ : ∀ x, α x = ρ x) (C : ℝ)
    (hC : ∀ j ≤ 2, ∀ x, metricExteriorInnerAt g x
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y))^[j]) ρ x)
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y))^[j]) ρ x) ≤ C) :
    ‖smoothFormToAlternatingL2 g 2 (((metricHodgeLaplacian3Two g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α)‖ ≤
      (1 + c) ^ 2 *
        Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * C) := by
  have hB (j : ℕ) (hj : j ≤ 2) :
      ‖smoothFormToAlternatingL2 g 2 ((metricHodgeLaplacian3Two g o ^ j) α)‖ ≤
        Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * C) :=
    Real.le_sqrt_of_sq_le
      (smoothFormToAlternatingL2_hodge_pow_norm_sq_le_of_pointwise3 g o j α ρ hρ C (hC j hj))
  have h0 := hB 0 (Nat.zero_le 2)
  have h1 := hB 1 one_le_two
  have h2 := hB 2 le_rfl
  rw [pow_zero, Module.End.one_apply] at h0
  rw [pow_one] at h1
  rw [shifted_sq_apply_GaussianColumnResidualL2, map_add, map_add, map_smul, map_smul]
  exact norm_shifted_sq_le_GaussianColumnResidualL2 hc h2 h1 h0

/-- **L² forcing bounds from pointwise bounds.** Let `R s = P' s - L (P s)` be the raw
residual of the Gaussian column. If on `0 < s ≤ 1` the residual is pointwise `≤ A₁ s⁴` in
the squared exterior metric and its second iterate under the shifted pointwise operator
`σ ↦ c₀ σ - L σ`, `c₀ = ‖K‖ + 1`, is pointwise `≤ A₁`, then the forcing satisfies the two
L² hypotheses of the column remainder engine with `A = √(2 vol(M) A₁)`. -/
theorem gaussianColumnResidualForm_L2_bounds_of_pointwise3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ) (A₁ : ℝ)
    (h0 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (gaussianColumnDerivForm3 d e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm3 d e he β N s y) q -
            metricTwoFormCurvaturePotential g q (gaussianColumnForm3 d e he β N s q)))
        (gaussianColumnDerivForm3 d e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm3 d e he β N s y) q -
            metricTwoFormCurvaturePotential g q (gaussianColumnForm3 d e he β N s q))) ≤
          A₁ * s ^ 4)
    (h2 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (((fun σ y => (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[2])
          (fun q => gaussianColumnDerivForm3 d e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm3 d e he β N s y) q -
              metricTwoFormCurvaturePotential g q (gaussianColumnForm3 d e he β N s q))) q)
        (((fun σ y => (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[2])
          (fun q => gaussianColumnDerivForm3 d e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm3 d e he β N s y) q -
              metricTwoFormCurvaturePotential g q (gaussianColumnForm3 d e he β N s q))) q) ≤
          A₁) :
    (∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖smoothFormToAlternatingL2 g 2 (gaussianColumnResidualForm3 g o d e he β N s)‖ ≤
        Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁) *
          s ^ 2) ∧
    (∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖smoothFormToAlternatingL2 g 2 (((metricHodgeLaplacian3Two g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (gaussianColumnResidualForm3 g o d e he β N s))‖ ≤
        Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁)) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have h := smoothFormToAlternatingL2_shiftedHodge_pow_norm_sq_le_of_pointwise3 g o
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) 0
      (gaussianColumnResidualForm3 g o d e he β N s) _
      (gaussianColumnResidualForm_apply_eq_raw3 g o d e he β N s) (A₁ * s ^ 4) (h0 s hs)
    rw [pow_zero, Module.End.one_apply] at h
    have h' : ‖smoothFormToAlternatingL2 g 2 (gaussianColumnResidualForm3 g o d e he β N s)‖ ^ 2 ≤
        2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁ * (s ^ 2) ^ 2 :=
      h.trans_eq (by ring)
    have h'' := Real.le_sqrt_of_sq_le h'
    rw [Real.sqrt_mul' _ (sq_nonneg (s ^ 2)), Real.sqrt_sq (sq_nonneg s)] at h''
    exact h''
  · exact Real.le_sqrt_of_sq_le
      (smoothFormToAlternatingL2_shiftedHodge_pow_norm_sq_le_of_pointwise3 g o
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) 2
        (gaussianColumnResidualForm3 g o d e he β N s) _
        (gaussianColumnResidualForm_apply_eq_raw3 g o d e he β N s) A₁ (h2 s hs))

/-- **L² forcing bounds from pointwise bounds of the unshifted iterates.** Let
`R s = P' s - L (P s)` be the raw residual of the Gaussian column and
`L = rawBundleConnLap - K` the pointwise heat operator. If on `0 < s ≤ 1` the residual is
pointwise `≤ A₁ s⁴` in the squared exterior metric and its iterates `L^[j] (R s)`,
`j ≤ 2`, are pointwise `≤ A₁`, then the forcing satisfies the two L² hypotheses of the
column remainder engine with `A = (‖K‖ + 2)² √(2 vol(M) A₁)`. -/
theorem gaussianColumnResidualForm_L2_bounds_of_pointwise_iterates3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ) (A₁ : ℝ)
    (h0 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (gaussianColumnDerivForm3 d e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm3 d e he β N s y) q -
            metricTwoFormCurvaturePotential g q (gaussianColumnForm3 d e he β N s q)))
        (gaussianColumnDerivForm3 d e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm3 d e he β N s y) q -
            metricTwoFormCurvaturePotential g q (gaussianColumnForm3 d e he β N s q))) ≤
          A₁ * s ^ 4)
    (hL : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ j ≤ 2, ∀ q : M, metricExteriorInnerAt g q
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y))^[j])
          (fun q => gaussianColumnDerivForm3 d e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm3 d e he β N s y) q -
              metricTwoFormCurvaturePotential g q (gaussianColumnForm3 d e he β N s q))) q)
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y))^[j])
          (fun q => gaussianColumnDerivForm3 d e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm3 d e he β N s y) q -
              metricTwoFormCurvaturePotential g q (gaussianColumnForm3 d e he β N s q))) q) ≤
          A₁) :
    (∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖smoothFormToAlternatingL2 g 2 (gaussianColumnResidualForm3 g o d e he β N s)‖ ≤
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 2) ^ 2 *
          Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁) *
          s ^ 2) ∧
    (∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖smoothFormToAlternatingL2 g 2 (((metricHodgeLaplacian3Two g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (gaussianColumnResidualForm3 g o d e he β N s))‖ ≤
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 2) ^ 2 *
          Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁)) := by
  have hK : (0 : ℝ) ≤ ‖alternatingL2TwoFormCurvaturePotential g‖ + 1 := by positivity
  have hone : (1 : ℝ) ≤ (‖alternatingL2TwoFormCurvaturePotential g‖ + 2) ^ 2 :=
    one_le_pow₀ (by linarith)
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have h := smoothFormToAlternatingL2_hodge_pow_norm_sq_le_of_pointwise3 g o 0
      (gaussianColumnResidualForm3 g o d e he β N s) _
      (gaussianColumnResidualForm_apply_eq_raw3 g o d e he β N s) (A₁ * s ^ 4) (h0 s hs)
    rw [pow_zero, Module.End.one_apply] at h
    have h' : ‖smoothFormToAlternatingL2 g 2 (gaussianColumnResidualForm3 g o d e he β N s)‖ ^ 2 ≤
        2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁ * (s ^ 2) ^ 2 :=
      h.trans_eq (by ring)
    have h'' := Real.le_sqrt_of_sq_le h'
    rw [Real.sqrt_mul' _ (sq_nonneg (s ^ 2)), Real.sqrt_sq (sq_nonneg s)] at h''
    have hnn : 0 ≤ Real.sqrt
        (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁) * s ^ 2 :=
      mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg s)
    exact h''.trans ((le_mul_of_one_le_left hnn hone).trans_eq (mul_assoc _ _ _).symm)
  · have h := smoothFormToAlternatingL2_shiftedHodge_sq_norm_le_of_pointwise_iterates3 g o hK
      (gaussianColumnResidualForm3 g o d e he β N s) _
      (gaussianColumnResidualForm_apply_eq_raw3 g o d e he β N s) A₁ (hL s hs)
    have hc : (1 : ℝ) + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) =
        ‖alternatingL2TwoFormCurvaturePotential g‖ + 2 := by ring
    rw [hc] at h
    exact h

end TwoForm

end Analysis

end PortGaussianColumnResidualL2

section PortRadialHeatColumnExpansion
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology

namespace Analysis

section Algebra

/-- The Euclidean heat kernel in closed form (copied from the pinned library, where it
is private). -/
private theorem columnExpansion_heatKernel_eq_rpow_RadialHeatColumnExpansion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (z : E) :
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel t z =
      (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  have hsqrt : (Real.sqrt t) ^ Module.finrank ℝ E =
      t ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ ht.le, Real.rpow_natCast]
  unfold DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatScale
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeat
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeatMass
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt ht.le, hsqrt]
  have he : -(4 : ℝ)⁻¹ * (t⁻¹ * ‖z‖ ^ 2) = -‖z‖ ^ 2 / (4 * t) := by ring
  rw [he]
  have hpi : Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi := by ring
  rw [hpi, ← mul_assoc]
  congr 1
  rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) ht.le,
    mul_inv_rev]

/-- A Gaussian polynomial whose energy is half the squared norm of a model vector
wherever the cut-off is nonzero, and whose coefficients carry the squared cut-off, is the
squared cut-off times the Euclidean heat kernel times the uncut polynomial. -/
private theorem gaussian_smul_sum_eq_heatKernel_smul_sum_RadialHeatColumnExpansion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (N : ℕ)
    (b u : ℕ → V) (x ey : ℝ) (z : E) {s : ℝ} (hs : 0 < s)
    (hb : ∀ k ≤ N, b k = x ^ 2 • u k) (he : x ≠ 0 → ey = ‖z‖ ^ 2 / 2) :
    ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-ey / (2 * s))) •
        ∑ k ∈ Finset.range (N + 1), s ^ k • b k =
      (x ^ 2 * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s (-z)) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • u j := by
  have hsum : ∑ k ∈ Finset.range (N + 1), s ^ k • b k =
      x ^ 2 • ∑ k ∈ Finset.range (N + 1), s ^ k • u k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k hk => by
      rw [hb k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_comm]
  rw [hsum, smul_smul]
  by_cases hx : x = 0
  · rw [hx, zero_pow two_ne_zero, mul_zero, zero_mul]
  · have hexp : -ey / (2 * s) = -‖z‖ ^ 2 / (4 * s) := by
      rw [he hx]
      ring
    rw [columnExpansion_heatKernel_eq_rpow_RadialHeatColumnExpansion hs, norm_neg, hexp, mul_comm (x ^ 2)]

end Algebra

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
private instance tangentFiberBundle_RadialHeatColumnExpansion : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private instance tangentVectorBundle_RadialHeatColumnExpansion : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)
private instance tangentSmoothVectorBundle_RadialHeatColumnExpansion :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev metricTangentContinuity_RadialHeatColumnExpansion :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [metricTangentContinuity_RadialHeatColumnExpansion (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The fixed-centre column data and the column expansion up to the forcing bound: the
global energy, the global coefficient forms and the sets consumed by the uniform forcing
bound, the exact forcing on `W`, and the diagonal expansion of the heat kernel in terms
of any constant `A` bounding the forcing. -/
private theorem exists_column_data_and_expansion_of_isMetricNorm_RadialHeatColumnExpansion
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation I M 3) (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2)
      (W K₁ K₂ : Set M) (c : ℝ),
      (∀ q, 0 ≤ e q) ∧ IsOpen W ∧ IsClosed K₁ ∧ K₁ ⊆ W ∧ IsClosed K₂ ∧
      K₁ ∪ K₂ = Set.univ ∧ 0 < c ∧ (∀ q ∈ K₂, c ≤ e q) ∧
      (∀ q ∈ W, ∀ s : ℝ, 0 < s →
        gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β 6 s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s) q -
            metricTwoFormCurvaturePotential g q
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s q)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e q / (2 * s))) * s ^ 6) •
            (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => β 6 y) q -
              metricTwoFormCurvaturePotential g q (β 6 q))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 0 ≤ A →
        (∀ s ∈ Set.Ioc (0 : ℝ) 1,
          ‖smoothFormToAlternatingL2 g 2
            (gaussianColumnResidualForm3 g o (Module.finrank ℝ E : ℝ) e he β 6 s)‖ ≤
              A * s ^ 2 ∧
            ‖smoothFormToAlternatingL2 g 2
              (((metricHodgeLaplacian3Two g o +
                (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
                  (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
                (gaussianColumnResidualForm3 g o (Module.finrank ℝ E : ℝ) e he β 6 s))‖ ≤
              A) →
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel3 g o t ht p p a -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
            (twoFormHeatKernel3 g o t ht p p a -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
            ≤ (C * A * t) ^ 2 := by
  have hd : (Module.finrank ℝ E : ℝ) = 3 := by
    rw [o.dimension_eq]
    norm_num
  obtain ⟨C, hC, hcol⟩ := exists_twoFormHeat_gaussianColumn_remainder_bound3 g o
  obtain ⟨B, hB⟩ := exists_exponentialInverseBranch_zero_mem g hEnorm p
  obtain ⟨U₀, hU₀, hpU₀, -, hlim⟩ :=
    exists_radial_gaussian_column_shifted_initial_limit3 g o p 6
  obtain ⟨χ, e, W, K₁, K₂, c, hχ, hχp, hχs, -, hβ, he, he0, hep, heχ, hW, hK₁, -, hK₁W,
    hK₂, hcover, hc, hcK₂, -, hres⟩ :=
    exists_radialGaussianColumnData g hEnorm p B hB 6 hU₀ hpU₀
  obtain ⟨β, hβ⟩ := hβ a
  obtain ⟨P', hP', hP'lim⟩ := hlim χ hχ hχp (hχs.trans Set.inter_subset_left) a
  refine ⟨e, he, β, W, K₁, K₂, c, he0, hW, hK₁, hK₁W, hK₂, hcover, hc, hcK₂, ?_,
    C, hC, fun A hA hF t ht ht1 => ?_⟩
  · -- the exact forcing on `W`
    intro q hq s hs
    have h := hres a q hq s hs
    have hpoly : bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
        (fun j y => χ y ^ 2 • radialHeatCoefficientSection g p j a y) 6 =
        bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) 6 := by
      funext r y
      have hsum : ∑ k ∈ Finset.range (6 + 1),
            r ^ k • (χ y ^ 2 • radialHeatCoefficientSection g p k a y) =
          ∑ k ∈ Finset.range (6 + 1), r ^ k • β k y :=
        Finset.sum_congr rfl fun k hk => by
          rw [hβ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) y]
      change ((4 * Real.pi * r) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e y / (2 * r))) •
            ∑ k ∈ Finset.range (6 + 1),
              r ^ k • (χ y ^ 2 • radialHeatCoefficientSection g p k a y) =
        ((4 * Real.pi * r) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e y / (2 * r))) • ∑ k ∈ Finset.range (6 + 1), r ^ k • β k y
      rw [hsum]
    have hlast : (fun y => χ y ^ 2 • radialHeatCoefficientSection g p 6 a y) =
        fun y => β 6 y := funext fun y => (hβ 6 le_rfl y).symm
    rw [← hβ 6 le_rfl q, hpoly, hlast] at h
    rw [← (hasDerivAt_gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β 6 hs q).deriv]
    exact h
  · -- the expansion from a forcing bound
    have hPeq : ∀ s : ℝ, 0 < s →
        gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β 6 s = P' s := by
      intro s hs
      refine DFunLike.ext _ _ fun y => ?_
      rw [hP' s hs y, gaussianColumnForm_apply3]
      exact gaussian_smul_sum_eq_heatKernel_smul_sum_RadialHeatColumnExpansion 6 (fun k => β k y)
        (fun k => radialHeatCoefficientSection g p k a y) (χ y) (e y)
        ((framedExpDiffeo g p).symm y) hs (fun k hk => hβ k hk y)
        (fun hne => heχ y (subset_closure hne))
    have hcentre : gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β 6 t p =
        ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
          ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p := by
      have hsum : ∑ k ∈ Finset.range (6 + 1), t ^ k • β k p =
          ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p :=
        Finset.sum_congr rfl fun k hk => by
          rw [hβ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) p, hχp, one_pow, one_smul]
      rw [gaussianColumnForm_apply3]
      change ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e p / (2 * t))) • ∑ k ∈ Finset.range (6 + 1), t ^ k • β k p = _
      rw [hsum, hep, neg_zero, zero_div, Real.exp_zero, mul_one, hd]
    have hk := hcol A hA (Module.finrank ℝ E : ℝ) e he β 6 t ht ht1
      (fun s hs => (hF s ⟨hs.1, hs.2.le.trans ht1⟩).1)
      (fun s hs => (hF s ⟨hs.1, hs.2.le.trans ht1⟩).2) p
      (twoFormHeatKernel3 g o t ht p p a) (by
        refine (hP'lim t ht p).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        beta_reduce
        rw [hPeq ε hε])
    rw [hcentre] at hk
    exact hk

private theorem exists_column_expansion_of_isMetricNorm_of_residual_bound_RadialHeatColumnExpansion
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation I M 3) (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (hbound : ∀ (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
      (β : ℕ → DifferentialForm I M 2) (W K₁ K₂ : Set M) (c : ℝ),
      (∀ q, 0 ≤ e q) → IsOpen W → IsClosed K₁ → K₁ ⊆ W → IsClosed K₂ →
      K₁ ∪ K₂ = Set.univ → 0 < c → (∀ q ∈ K₂, c ≤ e q) →
      (∀ q ∈ W, ∀ s : ℝ, 0 < s →
        gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β 6 s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s) q -
            metricTwoFormCurvaturePotential g q
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s q)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e q / (2 * s))) * s ^ 6) •
            (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => β 6 y) q -
              metricTwoFormCurvaturePotential g q (β 6 q))) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ‖smoothFormToAlternatingL2 g 2
          (gaussianColumnResidualForm3 g o (Module.finrank ℝ E : ℝ) e he β 6 s)‖ ≤
            A * s ^ 2 ∧
          ‖smoothFormToAlternatingL2 g 2
            (((metricHodgeLaplacian3Two g o +
              (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
                (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
              (gaussianColumnResidualForm3 g o (Module.finrank ℝ E : ℝ) e he β 6 s))‖ ≤
            A) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      (twoFormMetricData g p).inner
        (twoFormHeatKernel3 g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        (twoFormHeatKernel3 g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        ≤ (A * t) ^ 2 := by
  obtain ⟨e, he, β, W, K₁, K₂, c, he0, hW, hK₁, hK₁W, hK₂, hcover, hc, hcK₂, hres, C, hC,
    hexp⟩ := exists_column_data_and_expansion_of_isMetricNorm_RadialHeatColumnExpansion g hEnorm o p a
  obtain ⟨A, hA, hF⟩ := hbound e he β W K₁ K₂ c he0 hW hK₁ hK₁W hK₂ hcover hc hcK₂ hres
  exact ⟨C * A, mul_nonneg hC hA, fun t ht ht1 => hexp A hA hF t ht ht1⟩

end Geometry

section Adapter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Instance adapter: a statement about a smooth Riemannian metric on a compact manifold
may be proved with the Riemannian bundle structure, the Riemannian distance and its
completeness available as instances. -/
private theorem of_riemannianBundle_instances_RadialHeatColumnExpansion (g : SmoothRiemannianMetric I M)
    {motive : Prop}
    (h : ∀ [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
      [IsRiemannianManifold I M] [CompleteSpace M]
      [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)],
      IsMetricNorm g → motive) : motive := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := inferInstance
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  exact h hEnorm

end Adapter

section FixedCentre
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Fixed-centre column expansion, conditional on the uniform forcing bound.** If the
forcing of every global Gaussian column of order six with a nonnegative energy, an exact
last-source residual on an open set `W`, and a positive energy gap on a closed set `K₂`
which together with a closed subset `K₁` of `W` covers the manifold, is `O(s²)` in L² and
bounded after two shifted Hodge Laplacians, then the two-form heat kernel on the diagonal
differs from the radial parametrix column of order six by `O(t)`. The hypothesis is
discharged in `exists_twoFormHeatKernel_diagonal_column_expansion3`. -/
theorem exists_twoFormHeatKernel_diagonal_column_expansion_of_residual_bound3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (hbound : ∀ (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
      (β : ℕ → DifferentialForm I M 2) (W K₁ K₂ : Set M) (c : ℝ),
      (∀ q, 0 ≤ e q) → IsOpen W → IsClosed K₁ → K₁ ⊆ W → IsClosed K₂ →
      K₁ ∪ K₂ = Set.univ → 0 < c → (∀ q ∈ K₂, c ≤ e q) →
      (∀ q ∈ W, ∀ s : ℝ, 0 < s →
        gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β 6 s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s) q -
            metricTwoFormCurvaturePotential g q
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s q)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e q / (2 * s))) * s ^ 6) •
            (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => β 6 y) q -
              metricTwoFormCurvaturePotential g q (β 6 q))) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ‖smoothFormToAlternatingL2 g 2
          (gaussianColumnResidualForm3 g o (Module.finrank ℝ E : ℝ) e he β 6 s)‖ ≤
            A * s ^ 2 ∧
          ‖smoothFormToAlternatingL2 g 2
            (((metricHodgeLaplacian3Two g o +
              (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
                (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
              (gaussianColumnResidualForm3 g o (Module.finrank ℝ E : ℝ) e he β 6 s))‖ ≤
            A) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      (twoFormMetricData g p).inner
        (twoFormHeatKernel3 g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        (twoFormHeatKernel3 g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        ≤ (A * t) ^ 2 := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  exact of_riemannianBundle_instances_RadialHeatColumnExpansion g fun hEnorm =>
    exists_column_expansion_of_isMetricNorm_of_residual_bound_RadialHeatColumnExpansion g hEnorm o p a hbound

/-- **Fixed-centre column expansion of the two-form heat kernel.** On a compact oriented
Riemannian three-manifold, for every centre `p` and every two-covector `a` at `p`, the heat
kernel on the diagonal `K(t, p, p) a` differs from the radial parametrix column of order
six, `(4πt)^(-3/2) Σ_{j ≤ 6} t^j U_j a (p)`, by at most `A * t` in the fibre metric at `p`,
for all `0 < t ≤ 1`. The constant `A` depends on `p` and `a`. -/
theorem exists_twoFormHeatKernel_diagonal_column_expansion3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      (twoFormMetricData g p).inner
        (twoFormHeatKernel3 g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        (twoFormHeatKernel3 g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        ≤ (A * t) ^ 2 := by
  have hd : (Module.finrank ℝ E : ℝ) = 3 := by
    rw [o.dimension_eq]
    norm_num
  refine exists_twoFormHeatKernel_diagonal_column_expansion_of_residual_bound3 g o p a
    fun e he β W K₁ K₂ c he0 hW hK₁ hK₁W hK₂ hcover hc hcK₂ hres => ?_
  obtain ⟨A₁, -, hA₁⟩ := exists_bound_gaussianColumn_heatResidual g he he0 β (hd.le.trans (by norm_num))
    (le_refl 6) hW hK₁.isCompact hK₂.isCompact hK₁W hcover hc hcK₂
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) hres
  have hL2 := gaussianColumnResidualForm_L2_bounds_of_pointwise3 g o
    (Module.finrank ℝ E : ℝ) e he β 6 A₁ (fun s hs q => (hA₁ s hs q).1)
    (fun s hs q => (hA₁ s hs q).2)
  exact ⟨_, Real.sqrt_nonneg _, fun s hs => ⟨hL2.1 s hs, hL2.2 s hs⟩⟩

end FixedCentre

end Analysis

end PortRadialHeatColumnExpansion

end IndexTheory
