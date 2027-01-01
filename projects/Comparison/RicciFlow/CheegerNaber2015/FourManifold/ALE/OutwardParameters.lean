/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.Gauge
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Dilation

/-! Physical parameters and exact overlap agreement along infinitely many outward scales. -/
noncomputable section
open Manifold Metric Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "X" Q => positiveRadius × RoundSphereQuotient.Q Q
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] {Q : RoundSphereQuotient V 3}
  {e : ℕ → PartialDiffeomorph J (𝓡 4) (X Q) M ∞} {δ : ℕ → ℝ}
  (H : ∀ i, DyadicShellGauge Q Q (e (i + 1)) (e i) (δ i))
  (D : (X Q) ≃ₘ⟮J, J⟯ (X Q))

/-- Transport from physical cone coordinates into each shell by exact similarities. -/
def outwardShellParameter : ℕ → (X Q) ≃ₘ⟮J, J⟯ (X Q)
  | 0 => D
  | i + 1 => (outwardShellParameter i).trans (H i).step.symm

/-- A single supported correction acts on each shell, independently of its distance
from the first scale. -/
def correctedOutwardParameter (i : ℕ) : (X Q) ≃ₘ⟮J, J⟯ (X Q) :=
  (((outwardShellParameter H D (i+1)).trans (H i).correction).trans (H i).step)

def correctedOutwardShell (i : ℕ) : PartialDiffeomorph J (𝓡 4) (X Q) M ∞ :=
  (correctedOutwardParameter H D i).toPartialDiffeomorph.trans (e i)

variable {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (hdouble : ∀ i, s (i + 1) = 2 * s i)
  (hD : ∀ z, (D z).1.val = z.1.val / s 0)
include hdouble hD

theorem outwardShellParameter_radius (i : ℕ) (z : X Q) :
    (outwardShellParameter H D i z).1.val = z.1.val / s i := by
  induction i with
  | zero => exact hD z
  | succ i ih =>
    let u := outwardShellParameter H D i z
    have he := (H i).step_radius ((H i).step.symm u)
    rw [(H i).step.apply_symm_apply] at he
    change ((H i).step.symm u).1.val = _
    rw [hdouble,div_mul_eq_div_div_swap]
    change u.1.val = _ at ih
    linarith

theorem correctedOutwardParameter_radius (i : ℕ) (z : X Q) :
    |(correctedOutwardParameter H D i z).1.val - z.1.val / s i| ≤ 2 * δ i := by
  let u := outwardShellParameter H D (i+1) z
  have h := (H i).radial_displacement u
  have hr := outwardShellParameter_radius H D hdouble hD (i+1) z
  change u.1.val = _ at hr
  have hi : z.1.val/s i = 2*u.1.val := by rw [hr,hdouble,div_mul_eq_div_div_swap]; ring
  change |((H i).step ((H i).correction u)).1.val - _| ≤ _
  rw [(H i).step_radius,hi,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

include hs in
theorem correctedOutwardShell_agrees (i : ℕ) (z : X Q)
    (hz : z.1.val ∈ Icc (21 / 32 * s (i + 1)) (3 / 4 * s (i + 1))) :
    z ∈ (correctedOutwardShell H D i).source ∧
    correctedOutwardShell H D (i + 1) z = correctedOutwardShell H D i z := by
  let u := outwardShellParameter H D (i+1) z
  have hru : u.1.val = z.1.val/s (i+1) := outwardShellParameter_radius H D hdouble hD _ _
  have hu : u.1.val ∈ Icc (21/32) (3/4) := by
    rw [hru]; exact ⟨(le_div_iff₀ (hs _)).mpr hz.1,(div_le_iff₀ (hs _)).mpr hz.2⟩
  obtain ⟨hsrc,hm⟩ := (H i).agree u hu
  let v := outwardShellParameter H D (i+1+1) z
  have hv : v.1.val < 1/2 := by
    have hr := outwardShellParameter_radius H D hdouble hD (i+1+1) z
    change v.1.val = _ at hr
    rw [hr,div_lt_iff₀ (hs _),hdouble (i+1)]
    linarith [hz.2,hs (i+1)]
  have hstep : (H (i+1)).step v = u := (H (i+1)).step.apply_symm_apply u
  refine ⟨⟨mem_univ _,hsrc⟩,?_⟩
  change e (i+1) ((H (i+1)).step ((H (i+1)).correction v)) = _
  rw [(H (i+1)).fixed v hv,hstep]
  exact hm

end DifferentialGeometry.FourManifold
