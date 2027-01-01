/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingBilinearEvaluation

/-! # Operations preserving local smoothness and uniform moving derivative bounds -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
open BryantBlueprint
namespace BryantLaw
variable {ι D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local smoothness and a uniform finite-order bound at varying observation points. -/
structure SmoothMovingJets (L : Filter ι) (p : ι → D) (n : ℕ) (u : ι → D → E) : Prop where
  smooth : ∀ᶠ i in L, ContDiffAt ℝ ∞ (u i) (p i)
  bound : MovingJetBound L p n u

namespace SmoothMovingJets
variable {L : Filter ι} {p : ι → D} {n : ℕ}

theorem fixed {F : D → E} {x : D} (hp : Tendsto p L (𝓝 x)) (hs : ContDiffAt ℝ ∞ F x)
    (h : ∀ᶠ i in L, ContDiffAt ℝ ∞ F (p i)) : SmoothMovingJets L p n (fun _ => F) :=
  ⟨h,MovingJetBound.fixed hs hp⟩

theorem constant {a : ι → E} (h : ∃ K : ℝ, ∀ᶠ i in L, ‖a i‖ ≤ K) :
    SmoothMovingJets L p n (fun i _ => a i) :=
  ⟨.of_forall fun _ => contDiffAt_const,MovingJetBound.const h⟩

theorem constant_limit {a : ι → E} {A : E} (h : Tendsto a L (𝓝 A)) :
    SmoothMovingJets L p n (fun i _ => a i) :=
  constant ⟨_,(h.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hi => hi.le⟩

theorem comp {u : ι → D → E} {v : ι → E → F} (hu : SmoothMovingJets L p n u)
    (hv : SmoothMovingJets L (fun i => u i (p i)) n v) :
    SmoothMovingJets L p n (fun i => v i ∘ u i) :=
  ⟨(hu.smooth.and hv.smooth).mono fun _ hi => hi.2.comp _ hi.1,
    hu.bound.comp hv.bound (hu.smooth.and hv.smooth)⟩

theorem mul {u v : ι → D → ℝ} (hu : SmoothMovingJets L p n u) (hv : SmoothMovingJets L p n v) :
    SmoothMovingJets L p n (fun i x => u i x * v i x) :=
  ⟨(hu.smooth.and hv.smooth).mono fun _ hi => hi.1.mul hi.2,
    hu.bound.mul hv.bound (hu.smooth.and hv.smooth)⟩

theorem add {u v : ι → D → E} (hu : SmoothMovingJets L p n u) (hv : SmoothMovingJets L p n v) :
    SmoothMovingJets L p n (fun i x => u i x + v i x) :=
  ⟨(hu.smooth.and hv.smooth).mono fun _ hi => hi.1.add hi.2,
    hu.bound.add hv.bound (hu.smooth.and hv.smooth)⟩

theorem apply_pair {B : ι → D → CartesianBilinear} {a b : ι → D → Cart}
    (hB : SmoothMovingJets L p n B) (ha : SmoothMovingJets L p n a)
    (hb : SmoothMovingJets L p n b) :
    SmoothMovingJets L p n (fun i x => B i x (a i x) (b i x)) :=
  ⟨((hB.smooth.and ha.smooth).and hb.smooth).mono fun _ hi =>
      (hi.1.1.clm_apply hi.1.2).clm_apply hi.2,
    hB.bound.apply_pair ha.bound hb.bound hB.smooth ha.smooth hb.smooth⟩

end SmoothMovingJets
end BryantLaw
