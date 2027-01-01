/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.NativeCutoffEnergyForm

/-!
# Original physical-volume integration of native cutoff energy

Finite holomorphic partitions assemble existing chart change of variables.
Compact localization, rather than compactness of the original manifold,
provides integrability. All gradients, measures and forms are native.
-/
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace ComplexManifold.NativePhysicalEnergyIntegral
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open PotentialCurrent

universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem cutoff_apply (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    differentialWedge u (manifoldDc J u u.contMDiff) x ![v, w] =
      (mvfderiv 𝓘(ℝ, E) u x w * mvfderiv 𝓘(ℝ, E) u x (J x v) -
        mvfderiv 𝓘(ℝ, E) u x v * mvfderiv 𝓘(ℝ, E) u x (J x w)) / 2 := by
  rw [differentialWedge_apply, Fin.sum_univ_two]
  simp [manifoldDc_apply, show Fin.removeNth (1 : Fin 2) ![v, w] (0 : Fin 1) = v from rfl]
  ring

private theorem cutoff_invariant (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ∀ x v w, differentialWedge u (manifoldDc J u u.contMDiff) x ![J x v, J x w] =
      differentialWedge u (manifoldDc J u u.contMDiff) x ![v, w] := by
  intro x v w
  rw [cutoff_apply, cutoff_apply]
  simp only [J, canonicalRealTangentJ_sq, map_neg]
  ring

omit [FiniteDimensional ℂ E] in
private theorem power_apply (A : Form E M 2) (x : M) (p : ℕ) :
    (formWedgePow A p x : E [⋀^Fin (2 * p)]→L[ℝ] ℝ) =
      MixedTrace.exteriorPower (A x) p := by
  induction p with
  | zero => ext v; rfl
  | succ p ih =>
    change ContinuousAlternatingMap.domDomCongr (finCongr _)
      ((A x : E [⋀^Fin 2]→L[ℝ] ℝ) ∧[ℝ] (formWedgePow A p x)) = _
    rw [ih]
    rfl

private theorem energy_assoc {n : ℕ} (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (T : Form E M (2 * n)) :
    castForm (by omega : 1 + 2 * n + 1 = 2 * (n + 1))
      (differentialWedge u (wedge (manifoldDc J u u.contMDiff) T)) =
    castForm (by omega : 2 + 2 * n = 2 * (n + 1))
      (wedge (differentialWedge u (manifoldDc J u u.contMDiff)) T) := by
  let du := exteriorDerivative (ofFunctionMap u)
  change castForm _ (castForm (by omega) (wedge du (wedge (manifoldDc J u u.contMDiff) T))) =
    castForm _ (wedge (castForm (by omega) (wedge du (manifoldDc J u u.contMDiff))) T)
  rw [castForm_wedge_left, castForm_castForm, castForm_castForm]
  have he := wedge_assoc du (manifoldDc J u u.contMDiff) T
  change castForm (by omega : 1 + (1 + 2 * n) = 1 + 1 + 2 * n)
    (wedge du (wedge (manifoldDc J u u.contMDiff) T)) =
    wedge (wedge du (manifoldDc J u u.contMDiff)) T at he
  rw [← he, castForm_castForm]

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M]

/-- Compact smooth localization identifies the actual physical mixed trace
integral with the native oriented top-form integral, on possibly noncompact M. -/
theorem integral_mul_complexTrace {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : Form E M 2)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (ha : ∀ x v w, a x ![J x v, J x w] = a x ![v, w])
    (b : Module.Basis (Fin (2 * (n + 1))) ℝ E) (hb : MixedTrace.IsComplexPairedBasis b)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hf : HasCompactSupport (⇑f)) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
    And (Integrable (fun x => f x * MixedTrace.complexTrace g a x)
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g))
    ((∫ x, f x * MixedTrace.complexTrace g a x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) =
      (n.factorial : ℝ)⁻¹ * topIntegral b
        (f • castForm (by omega) (wedge a (formWedgePow (canonicalFundamentalForm g) n)))) := by
  classical
  borelize E
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  refine ⟨MixedTrace.integrable_mul_complexTrace g a f f.contMDiff hf, ?_⟩
  let τ : Form E M (2 * (n + 1)) := (n.factorial : ℝ)⁻¹ •
    castForm (by omega) (wedge a (formWedgePow (canonicalFundamentalForm g) n))
  have hτ (x : M) : (τ x : E [⋀^Fin (2 * (n + 1))]→L[ℝ] ℝ) =
      MixedTrace.mixedTop n (a x) (canonicalFundamentalForm g x) := by
    change (n.factorial : ℝ)⁻¹ • ContinuousAlternatingMap.domDomCongr (finCongr _)
      ((a x : E [⋀^Fin 2]→L[ℝ] ℝ) ∧[ℝ]
        (formWedgePow (canonicalFundamentalForm g) n x)) = _
    rw [power_apply]
    rfl
  have hcoeff (c : OpenPartialHomeomorph M E) (z : E) :
      chartTopCoefficient c b τ z = MixedTrace.chartCoefficient c b
        (fun x => MixedTrace.mixedTop n (a x) (canonicalFundamentalForm g x)) z :=
    congrArg (fun L : E [⋀^Fin (2 * (n + 1))]→L[ℝ] ℝ =>
      L (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z (b i))) (hτ (c.symm z))
  obtain ⟨P⟩ := exists_finiteChartPartition_holomorphic (E := E) (M := M) hf
  let F : P.ι → C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := fun i => P.ρ i * f
  have hFc (i : P.ι) : HasCompactSupport (⇑(F i)) := hf.mul_left
  have hFs (i : P.ι) : tsupport (⇑(F i)) ⊆ (P.chart i).source :=
    tsupport_mul_subset_left.trans (P.tsupport_subset i)
  have hFi (i : P.ι) : Integrable (fun x => F i x * MixedTrace.complexTrace g a x) μ :=
    MixedTrace.integrable_mul_complexTrace g a (F i) (F i).contMDiff (hFc i)
  have hsum (x : M) : (∑ i, F i x * MixedTrace.complexTrace g a x) =
      f x * MixedTrace.complexTrace g a x := by
    change (∑ i, P.ρ i x * f x * MixedTrace.complexTrace g a x) = _
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    by_cases hx : x ∈ tsupport (⇑f)
    · rw [← finsum_eq_sum_of_fintype, P.ρ.sum_eq_one hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul]
  have hsupport : ∀ x, x ∉ tsupport (⇑f) → (f • τ) x = 0 := by
    intro x hx
    change f x • τ x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hglobal : (∫ x, f x * MixedTrace.complexTrace g a x ∂μ) = topIntegral b (f • τ) := by
    calc
      _ = ∫ x, ∑ i, F i x * MixedTrace.complexTrace g a x ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => (hsum x).symm)
      _ = ∑ i, ∫ x, F i x * MixedTrace.complexTrace g a x ∂μ :=
        integral_finsetSum _ (fun i _ => hFi i)
      _ = finiteChartIntegral P b (f • τ) := by
        unfold finiteChartIntegral
        apply Finset.sum_congr rfl
        intro i _
        have hi := (MixedTrace.integral_mul_complexTrace_eq_chart hd g a hg ha
          (P.chart i) (P.chart_mem i) b hb (F i) (F i).contMDiff (hFc i) (hFs i)).2
        rw [hi]
        unfold chartTopIntegral
        apply integral_congr_ae
        filter_upwards [] with z
        rw [chartTopCoefficient_fun_smul, chartTopCoefficient_fun_smul, hcoeff]
        change (P.ρ i ((P.chart i).symm z) * f ((P.chart i).symm z)) * _ = _
        ring
      _ = topIntegral b (f • τ) :=
        (topIntegral_eq_finiteChartIntegral P b (f • τ) hf hsupport).symm
  have hscale : f • τ = (n.factorial : ℝ)⁻¹ •
      (f • castForm (by omega) (wedge a (formWedgePow (canonicalFundamentalForm g) n))) :=
    ContMDiffSection.ext fun x => smul_comm (f x) ((n.factorial : ℝ)⁻¹) _
  rw [hscale, topIntegral_smul] at hglobal
  exact hglobal

/-- Localized actual gradient energy equals the original top-form integral,
with integrability and the exact 2/n! normalization proved. -/
theorem integral_cutoff_energy {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (b : Module.Basis (Fin (2 * (n + 1))) ℝ E) (hb : MixedTrace.IsComplexPairedBasis b)
    (f u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hf : HasCompactSupport (⇑f)) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
    And (Integrable (fun x => f x * g.inner x (gradFun g u x) (gradFun g u x))
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g))
    ((∫ x, f x * g.inner x (gradFun g u x) (gradFun g u x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) =
      (2 / (n.factorial : ℝ)) * topIntegral b
        (f • castForm (by omega : 1 + 2 * n + 1 = 2 * (n + 1))
          (differentialWedge u (wedge (manifoldDc J u u.contMDiff)
            (formWedgePow (canonicalFundamentalForm g) n))))) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have ht := integral_mul_complexTrace hd g
    (differentialWedge u (manifoldDc J u u.contMDiff)) hg (cutoff_invariant u) b hb f hf
  have he (x : M) : f x * g.inner x (gradFun g u x) (gradFun g u x) =
      2 * (f x * MixedTrace.complexTrace g
        (differentialWedge u (manifoldDc J u u.contMDiff)) x) := by
    rw [NativeCutoffEnergyForm.complexTrace_cutoff hd g hg u x]
    ring
  refine ⟨(ht.1.const_mul 2).congr (Eventually.of_forall fun x => (he x).symm), ?_⟩
  simp_rw [he]
  rw [integral_const_mul, ht.2, ← energy_assoc u (formWedgePow (canonicalFundamentalForm g) n)]
  ring

end ComplexManifold.NativePhysicalEnergyIntegral
