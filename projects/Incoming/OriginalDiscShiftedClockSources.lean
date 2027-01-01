/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscShiftedClock
import OriginalDiscPullbackMetricSources

/-! # The disc gauge from the physical moving metric -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
open DifferentialGeometry.Geometry
variable [T2Space M]

open DifferentialGeometry.Integral.Measure

/-- Supply the moving gauge and all tangent tests directly
from the intrinsic flow and the local background potentials.
The adapted coefficient uses physical volume units and its
logarithmic curvature is the prescribed affine slope. -/
def nativeDiscPhysicalGaugeContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ (Ω : TopologicalSpace.Opens M) (hn : Nonempty Ω) [SigmaCompactSpace Ω]
    (g : ℝ → SmoothRiemannianMetric II Ω)
    (f v : ℝ → C^∞⟮II, Ω; ℝ⟯) (A χ : Form E Ω 2) (a T s b C V : ℝ)
    {ι : Type*} [Fintype ι] (r : M → ι → ℝ) (α : ι → ℝ) (W : M → ℝ),
    a < s → 0 ≤ b → s + b < T →
    (∀ x : Ω, 0 < W x ∧ ∀ i, 0 < r x i) →
    ContinuousOn (fun p : ℝ × Ω => f p.1 p.2) (Ioo a T ×ˢ univ) →
    ContinuousOn (fun p : ℝ × Ω => v p.1 p.2) (Ioo a T ×ˢ univ) →
    (∀ t ∈ Ioo a T, ∀ x, HasDerivAt (fun u => f u x) (v t x) t) →
    (∀ t ∈ Icc s (s + b), ∀ x, |f t x| ≤ C ∧ |v t x| ≤ V) →
    (∀ t ∈ Icc s (s + b), CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
      ∀ x : Ω, v t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x /
        (W x * ∏ i, r x i ^ (α i)))) →
    ∀ (c : M → OpenPartialHomeomorph M E) (U : M → Set E) (P Q : M → E → ℝ)
      (e : M → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Z : M → ℝ),
      let S := fun p => (c p).subtypeRestr hn
      let H := fun p => pullbackMetricCoefficients h (c p).symm
      let G := fun p t => pullbackMetricCoefficients (g (s + t)) (S p).symm
      let R := fun p z =>
        let x := (c p).symm z
        let D := Matrix.of (fun i j => H p z (e p i) (e p j))
        Z p * Real.sqrt D.det * (W x * ∏ i, r x i ^ (α i))
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M ∧ U p ⊆ (c p).target ∧ 0 < Z p ∧
        ContDiffOn ℝ 2 (P p) (U p) ∧ ContDiffOn ℝ 2 (Q p) (U p) ∧ IsOpen (U p)) →
      (∀ p, ∀ z ∈ U p ∩ (S p).target,
        let x := (S p).symm z
        let d := mfderiv II II (S p).symm z
        let L := fun y => 2 * Real.log (R p y)
        ContDiffAt ℝ 2 L z ∧
        (∀ w, nativeDiscLevi (P p) z w = (A + s • χ) x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (Q p) z w = χ x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (Q p) z w = nativeDiscLevi L z w)) →
      ∃ φ ν : ℝ → M → ℝ, (∀ t, ∀ x : Ω, φ t x = f (s + t) x ∧ ν t x = v (s + t) x) ∧
        nativeDiscGlobalGauge Ω c U (Ioo (a - s) (T - s)) φ ν P Q R Z e G C b ∧
        (∀ t ∈ Ioc 0 b, ∀ x ∈ Ω, |ν t x| ≤ V) ∧
        (∀ p, ∀ x ∈ Ω, x ∈ (c p).source → c p x ∈ U p →
          let D := Matrix.of (fun i j => H p (c p x) (e p i) (e p j))
          R p (c p x) / (Z p * Real.sqrt D.det) = W x * ∏ i, r x i ^ (α i)) ∧
        ∀ p, ∀ x : Ω, (x : M) ∈ (c p).source →
          ∃ z : TangentSpace II x → E, ∀ u,
            H p (c p x) (z u) (z u) = (h.restrictOpen Ω).inner x u u ∧
            ∀ t, G p t (c p x) (z u) (z u) = (g (s + t)).inner x u u

/-- The chart time derivative and both metric coefficients
are evaluated on the translated original path. Restriction
does not change the spatial germ or the overlap differential. -/
theorem native_disc_physical_gauge (h : SmoothRiemannianMetric II M) :
    nativeDiscPhysicalGaugeContract h := by
  intro Ω hn _ g f v A χ a T s b C V ι _ r α W ha _ hb hw hf hv hd hB hg
    c U P Q e Z S H G R hc hq
  obtain ⟨φ, ν, he, hi, hφ, hν, ht, hbound⟩ := native_disc_shifted_clock Ω
    (fun t => ⇑(f t)) (fun t => ⇑(v t)) a T s b C V ha hb hf hv hd hB
  have htime t (ht : t ∈ Icc 0 b) : s + t ∈ Icc s (s + b) :=
    ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 s⟩
  have hs p := native_disc_restricted_frames h Ω hn (c p) (hc p).1
  have hm p t := native_disc_pullback_metric (g (s + t)) (S p) (hs p).1
  have hmem p (x : Ω) (hx : (x : M) ∈ (c p).source) : x ∈ (S p).source := by
    rw [show (S p).source = Subtype.val ⁻¹' (c p).source from (c p).subtypeRestr_source hn]
    exact hx
  have hden p z (hz : z ∈ (S p).target) :
      let x := (S p).symm z
      let D := Matrix.of (fun i j => H p z (e p i) (e p j))
      0 < R p z ∧ R p z / (Z p * Real.sqrt D.det) = W x * ∏ i, r x i ^ (α i) ∧
      (∀ t ∈ Icc 0 b, let B := Matrix.of (fun i j => G p t z (e p i) (e p j))
        ν t ((c p).symm z) = 2 * Real.log (Z p * Real.sqrt B.det / R p z)) ∧
      ∃ l : TangentSpace II x → E, ∀ u,
        H p z (l u) (l u) = (h.restrictOpen Ω).inner x u u ∧
        ∀ t, G p t z (l u) (l u) = (g (s + t)).inner x u u := by
    let x := (S p).symm z
    have hx : (x : M) = (c p).symm z := (c p).subtypeRestr_symm_apply hn hz
    have hH : H p z = pullbackMetricCoefficients (h.restrictOpen Ω) (S p).symm z :=
      ((hs p).2.2.1 hz).symm
    obtain ⟨hpos, hratio, hspeed, l, hl⟩ := native_disc_density_slice (h.restrictOpen Ω)
      (S p) z (e p) (fun t => g (s + t)) (fun t => ⇑(v (s + t))) (Icc 0 b)
      (r x) α (W x) (Z p) (hm p 0).1 hz (hw x).2 (hw x).1 (hc p).2.2.1
      (fun t h => (hg _ (htime t h)).2.2 x)
    dsimp only [R]
    rw [← hx, hH]
    refine ⟨hpos, hratio, ?_, l, fun u => ⟨(hl u).2.1, (hl u).2.2⟩⟩
    intro t ht
    rw [(he t x).2]
    exact hspeed t ht
  refine ⟨φ, ν, he, ⟨isOpen_Ioo, hi, hφ, hν, ht, fun t h x hx => (hbound t h x hx).1,
    ?_, ?_⟩, fun t h x hx => (hbound t ⟨h.1.le, h.2⟩ x hx).2, ?_, ?_⟩
  · intro p
    obtain ⟨_, hu, hz, hp, hQ, ho⟩ := hc p
    refine ⟨hu, hz, hp.continuousOn, hQ.continuousOn, ?_⟩
    intro t htt Y
    have hy : Y ⊆ (S p).target := by
      rw [show (S p).target = _ from (hs p).2.1]
      exact fun z hz => ⟨hu hz.1, hz.2⟩
    refine ⟨(hm p t).2.1.continuousOn.mono hy, ?_⟩
    intro L u z hzy
    have hz' := hy hzy
    obtain ⟨hL, h₁, h₂, h₃⟩ := hq p z ⟨hzy.1, hz'⟩
    obtain ⟨hk, ha', _⟩ := hg _ (htime t htt)
    have heq : u =ᶠ[𝓝 z] (⇑(f (s + t)) ∘ (S p).symm) := by
      filter_upwards [(S p).open_target.mem_nhds hz'] with y hy'
      have hx : ((S p).symm y : M) = (c p).symm y := (c p).subtypeRestr_symm_apply hn hy'
      exact (congrArg (φ t) hx.symm).trans (he t ((S p).symm y)).1
    obtain ⟨hreg, hlev⟩ := native_disc_metric_slice (g (s + t)) hk A χ s t (f (s + t))
      ha' (S p).symm z u (P p) (Q p) (contMDiffAt_symm_of_mem_maximalAtlas (hs p).1 hz')
      heq h₁ h₂
    have hd' := hden p z hz'
    have hpos := (hm p t).2.2.1 z hz'
    exact ⟨hp.contDiffAt (ho.mem_nhds hzy.1), hQ.contDiffAt (ho.mem_nhds hzy.1), hreg,
      hd'.1, hL, h₃, hpos.1, hpos.2, hlev, hd'.2.2.1 t htt⟩
  · intro p q x hx hp _ hq' _ τ
    have h := (hs p).2.2.2 (c q) (hc q).1 ⟨x, hx⟩ hp hq'
    exact ⟨h.1, fun t _ w => h.2 (g (s + t)) w w⟩
  · intro p x hx hp _ D
    let y : Ω := ⟨x, hx⟩
    have hpy := hmem p y hp
    have h := (hden p (S p y) ((S p).map_source hpy)).2.1
    rw [(S p).left_inv hpy] at h
    exact h
  intro p x hp
  have hpx := hmem p x hp
  have h := (hden p (S p x) ((S p).map_source hpx)).2.2.2
  rw [(S p).left_inv hpx] at h
  exact h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_physical_gauge))

end DifferentialGeometry.PDE.RicciFlow
end
