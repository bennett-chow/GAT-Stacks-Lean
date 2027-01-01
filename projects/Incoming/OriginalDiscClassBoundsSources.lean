/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClassBounds
import OriginalDiscLowerMassSources

/-! # Uniform Sobolev inequality for the original affine path -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
variable [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation

private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

/-- Resolve the uniform support inputs and the strong inequality
for the given family from its scalar path and the resolution data. -/
def nativeDiscUniformSobolevContract (h : SmoothRiemannianMetric II M) : Prop :=
  IsCompact (univ : Set M) → ConnectedSpace M → CanonicalKahlerPotential.IsKahler h →
  ∀ {ι : Type*} [Fintype ι] (α : ι → ℝ), (∀ i, -1 < α i) →
    ∀ (r : M → ι → ℝ) (b : M → ℝ), (∀ i, Continuous fun y => r y i) →
    Continuous b → (∀ y, 0 < b y) → ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
    (∀ p, ∃ χ : OpenPartialHomeomorph M (Model (n + 2)),
      p ∈ χ.source ∧ χ p = 0 ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ χ.symm χ.target ∧
      ∃ (I : Finset ι) (j : ι → Fin (n + 2)),
        Set.InjOn j (I : Set ι) ∧ nativeDiscAxisGerms r p χ I j) →
  ∀ (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω], Nonempty Ω →
    let j := (Subtype.val : Ω → M)
    (∀ y i, 0 ≤ r y i) → (∀ y, y ∈ Ω ↔ 0 < ∏ i, r y i) →
    let W := fun x : Ω => b x * ∏ i, r x i ^ (α i)
    let P := fun C : Form E M 2 => DifferentialForm.pullback j contMDiff_subtype_val C
    ∀ (A B : Form E M 2) (φ : ℝ → C^∞⟮II, Ω; ℝ⟯)
      (g : ℝ → SmoothRiemannianMetric II Ω) (χ : Form E Ω 2) (T : ℝ),
    IsClosedReal11 A → IsClosedReal11 B → (∀ y, SemiposAt A y) → (∀ y, SemiposAt B y) →
    (∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt A y) →
    (∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt B y) →
    P A + T • χ = P B →
    nativeDiscAffineClockPath (h.restrictOpen Ω) φ g W (P A) χ T →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ P A x e + T * χ x e) →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
    let d : ℝ := Module.finrank ℂ E
    ∀ a ∈ Ioo 0 T, ∀ Q : ℝ, 1 < Q → 1 - 1 / Q ≤ 1 / (2 * d) →
    ∃ a₀ c D S : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < D ∧ 0 < S ∧ ∀ t ∈ Ico a T,
      let ν := riemannianVolumeMeasure II Ω (g t)
      nativeSupportSmall (g t) (1 / (2 * d)) a₀ c ∧ nativeSupportAll (g t) (1 - 1 / Q) D ∧
      ∀ u : Ω → ℝ, ContMDiff II 𝓘(ℝ, ℝ) ∞ u → HasCompactSupport u →
        (∫ x, |u x| ^ (2 * Q) ∂ν) ^ (1 / Q) ≤
          S * ((∫ x, (g t).inner x (gradFun (g t) u x) (gradFun (g t) u x) ∂ν) +
            ∫ x, u x ^ 2 ∂ν)

/-- Use the same physical measure in the density estimate and
the finite Poisson construction. Only the individual auxiliary
steps may depend on the thickening and compact test. -/
theorem native_disc_uniform_sobolev (h : SmoothRiemannianMetric II M) :
    nativeDiscUniformSobolevContract h := by
  unfold nativeDiscUniformSobolevContract
  intro hc hconn hh ι _ α hα r b hr hb hbp n hn hax Ω _ hne j hnn ho W P A B φ g χ T
    ha hb' hsa hsb hV hW hχ path hend hg d a ha' Q hQ hpow
  let : CompactSpace M := ⟨hc⟩
  let H := canonicalFundamentalForm h
  let ν := riemannianVolumeMeasure II M h
  let μ := (ν univ)⁻¹ • ν
  let ρ := ν.real univ
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  have hμ : μ.IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul ν (ENNReal.inv_ne_zero.mpr (measure_ne_top ν univ))
  have hμ₁ : IsProbabilityMeasure μ := by
    have hν : ν univ ≠ 0 := NeZero.ne _
    exact ⟨by rw [show μ = (ν univ)⁻¹ • ν from rfl, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hν (measure_ne_top ν univ)]⟩
  obtain ⟨h11, hp, hrec, hbound⟩ := native_disc_class_bounds h hc hh
  obtain ⟨C, _, hupper⟩ := hbound A B ha hb'
  obtain ⟨p, hpp, hdata⟩ := native_disc_moving_lp h hc hh.1 α hα
  obtain ⟨hρ, L, K, hL, hK, hf⟩ :=
    hdata r b hr hb hbp n hn hax Ω hne hnn ho φ g (P A) χ T path hend a ha'
  obtain ⟨δ, hδ, hmass⟩ := native_disc_segment_mass H hc h11 hp μ inferInstance hμ ρ A B
    hρ ha.2 hb'.2 hsa hsb hV hW
  have hd : 0 < d := by
    dsimp only [d]
    rw [hn]
    positivity
  have hs := native_moment_sobolev H j h11 hp K L δ Q p (Real.conjExponent p) C
    (Real.HolderConjugate.conjExponent hpp.1) hd hK hL.le hδ hQ hpow
  rw [hrec h11 hp] at hs
  obtain ⟨a₀, c, D, S, ha₀, hc₀, hD, hS, hsob⟩ := hs
  refine ⟨a₀, c, D, S, ha₀, hc₀, hD, hS, ?_⟩
  intro t ht
  have hT := ha'.1.trans ha'.2
  have ht' : t ∈ Ioo 0 T := ⟨ha'.1.trans_le ht.1, ht.2⟩
  have hs' : t / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht'.1.le hT.le, (div_le_one hT).mpr ht'.2.le⟩
  let θ := (1 - t / T) • A + (t / T) • B
  obtain ⟨hu, hpull⟩ := hupper T hT t ⟨ht'.1.le, ht'.2.le⟩
  obtain ⟨hφ, f, hfn, _, hmem, hKf, hsmooth, hmap, hratio⟩ := hf t ht
  have hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j := contMDiff_subtype_val
  have hi (x : Ω) : Function.Injective (mfderiv II II j x) := by
    intro u v he
    simp only [j, mfderiv_subtype_val_apply] at he
    exact he
  refine hsob θ (g t) hj Subtype.val_injective Ω.isOpen.isOpenMap_subtype_val hi ρ f (φ t)
    hφ (hg t ht') ?_ hρ hfn hmem hKf hsmooth hmap hratio ?_
  · change canonicalFundamentalForm (g t) = P θ + _
    rw [show P θ = P A + t • χ from hpull Ω χ hχ]
    exact (path.2.2.2.1 t ht').2
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε he he'
  obtain ⟨hform, hpos, hm, hlow⟩ := hmass _ hs' ε he
  obtain ⟨hup, hcl⟩ := hu ε ⟨le_of_lt he, le_of_lt he'⟩
  exact ⟨hm, hform, hpos, hup, hcl, hlow⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_uniform_sobolev))

end DifferentialGeometry.PDE.RicciFlow
end
