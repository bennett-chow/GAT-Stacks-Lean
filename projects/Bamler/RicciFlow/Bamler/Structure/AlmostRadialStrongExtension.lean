/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialWeakExtension
import RicciFlow.Bamler.Structure.SplittingExtensionParameters

/-! # Strong splitting extension away from almost vertices -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bamler III's splitting extension from the original strong coordinate data.
The smallness thresholds depend only on the displayed numerical parameters.
The resulting strong witness need not retain the original coordinates. -/
theorem IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ r Y A ε β ℓ ζ τ : ℝ} {p₀ p₁ : SlabPoint M a b}
    {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K p₀.2.1 δ r p₀.1 y)
    (hss : IsAlmostSelfsimilar S K p₀.2.1 δ r p₀.1)
    (hst : IsAlmostStatic S K p₀.2.1 δ r p₀.1)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart p₀.2.1 δ r) (hflow : Ioo a p₀.2.1 ⊆ J.regular)
    (hε : 0 < ε) (hβ : 0 < β)
    (hβcap : β ≤ splittingExtensionScaleFactor (Module.finrank ℝ E)
      (splittingExtensionWeakTolerance ε))
    (hℓ : ℓ ∈ Ioo (0 : ℝ) 1) (hζ : 0 < ζ)
    (hsmall : δ ≤ splittingExtensionThreshold (Module.finrank ℝ E) Y A ε ℓ β ζ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (p₀.2.1 - r ^ 2) p₀.2.1 p₀.1)
    (hbefore : p₁.2.1 ≤ p₀.2.1 - ε * r ^ 2)
    (hτrange : τ ∈ Icc (ζ * (ℓ * r) ^ 2)
      ((ℓ * r) ^ 2 / (8 * (Module.finrank ℝ E : ℝ)))) :
    let ho := splitting_time_order (T := p₀.2.1) hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos
    letI : PreconnectedSpace M :=
      hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le p₀.2.2.2)
    p₁ ∈ transportBall S.base.metric K hK p₀ (A * r) →
    let q := almostRadialPotential S.base.metric K p₀.2.1 r p₀.1 y
    (ℓ * r) ^ 2 ≤ τ⁻¹ * ∫ t in (p₁.2.1 - 2 * τ)..(p₁.2.1 - τ),
      ∫ x, max (q t x) 0 ∂conjugateKernelMeasure S.base.metric K p₁.2.1 p₁.1 t →
    ∃ v : Fin (k + 1) → ℝ → M → ℝ,
      IsStrongSplittingMap S.base.metric K p₁.2.1 ε (β * (ℓ * r)) p₁.1 v := by
  dsimp only
  intro hmem hpositive
  let n := Module.finrank ℝ E
  let η := splittingExtensionWeakTolerance ε
  let ζ₀ := min (min ζ (1 / 2)) (η * β ^ 2)
  let σ := splittingExtensionAnalyticErrorTolerance n η β ℓ
  let ρ := β * (ℓ * r)
  have hη := splittingExtensionWeakTolerance_spec hε
  have hσ := splittingExtensionAnalyticErrorTolerance_spec n hη.1.1 hβ hℓ.1
  have hparams := splittingExtensionThreshold_spec n Y A hε hℓ.1 hβ hζ
  have hζ₀ : ζ₀ ∈ Ioo (0 : ℝ) 1 := hparams.1
  have hsmallA : δ ≤ splittingExtensionErrorThreshold n Y A ε (ζ₀ * ℓ ^ 2) σ :=
    hsmall.trans hparams.2.2.2.2.1
  have hθ : 0 < ζ₀ * ℓ ^ 2 := mul_pos hζ₀.1 (sq_pos_of_pos hℓ.1)
  have hsource := splittingExtensionSourceTolerance_spec n Y A (ζ₀ * ℓ ^ 2) hε hσ.1
  have hthreshold := splittingExtensionErrorThreshold_spec n Y A hε hθ hσ.1
  have hδη : δ ≤ splittingExtensionSourceTolerance n Y A ε (ζ₀ * ℓ ^ 2) σ := by
    have hh := (hsmallA.trans hthreshold.2.2.1).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hh, hsource.1.1]
  have ho := splitting_time_order (T := p₀.2.1) hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos
  let : PreconnectedSpace M :=
    hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le p₀.2.2.2)
  have hdomains := hss.transport_radial_band_domains hK ha ⟨hℓ.1, hℓ.2.le⟩ hζ₀
    (le_min (hδη.trans hsource.2.1) (hδη.trans hsource.2.2.1)) hbefore hmem
  have hscale := splittingExtensionScaleFactor_spec n
    ⟨hη.1.1, hη.1.2.trans (by norm_num)⟩
  have hβsq : β ^ 2 ≤ η := (pow_le_pow_left₀ hβ.le hβcap 2).trans hscale.2.1
  have hρ : 0 < ρ := mul_pos hβ (mul_pos hℓ.1 hss.radius_pos)
  have hi := splitting_time_order (T := p₁.2.1) hη.1.1
    (hη.1.2.trans_lt (by norm_num)) hρ
  have hband := splittingExtension_innerBand_spec (U := p₁.2.1) (ℓ := ℓ) (r := r)
    hη.1 hβ hβsq (show min ζ (1 / 2) ∈ Ioo (0 : ℝ) 1 from
      ⟨lt_min hζ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩)
  have has : a ≤ splittingStart p₁.2.1 η ρ :=
    hdomains.2.2.1.trans (hband.2.1 (left_mem_Icc.mpr hi.1.le)).1
  have hUT : p₁.2.1 ≤ p₀.2.1 :=
    hbefore.trans (sub_le_self _ (mul_nonneg hε.le (sq_nonneg r)))
  have hSR (t : ℝ) (ht : t ∈ Ioo (splittingStart p₁.2.1 η ρ) p₁.2.1)
      (x : M) (V : TangentSpace I x) :
      -2 * ricciTensor (S.base.metric t) x V V ≤
        deriv (fun u => (S.base.metric u).inner x V V) t := by
    have hh := metricDerivAt S hS ⟨t, hflow ⟨has.trans_lt ht.1, ht.2.trans_le hUT⟩⟩ x V V
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) x (vec2 V V)) t at hh
    simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  have hw := hy.weak_splitting_snoc_almostRadial hss hst hS hK hg ha hflow
    hε hη.1 hβ hβcap hℓ hζ hsmall hanchor hbefore hτrange hmem hpositive
  exact exists_strongSplittingMap_of_weak hK hg has p₁.2.2.2 hε hη.1.1 hρ hη.2.2 hSR hw.2

end RicciFlow.Bamler.Structure
