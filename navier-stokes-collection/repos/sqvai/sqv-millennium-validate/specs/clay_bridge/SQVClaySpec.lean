/-
Copyright 2026 SQV (Skynet Quantum Ventures). All rights reserved.
Independent formalization of the Clay Mathematics Institute Millennium Prize Problem:
Existence and Smoothness of the Navier-Stokes Equation (Charles L. Fefferman, 2000).

Alternatives (C) and (D): Breakdown of Navier-Stokes Solutions.
-/

import Mathlib

namespace SQV.ClaySpec

noncomputable section

abbrev Space := EuclideanSpace Real (Fin 3)

def smoothOrder : WithTop (WithTop Nat) := WithTop.some Top.top

/-- Incompressibility: divergence of a vector field is the trace of its spatial Jacobian. -/
def divergence (v : Space -> Space) (x : Space) : Real :=
  (fderiv Real v x).trace Real Space

/-- Spatial unit coordinate vectors for periodic boundary conditions on the 3-torus. -/
def unitCoord (i : Fin 3) : Space :=
  EuclideanSpace.single i 1

/-- 1-periodicity in each spatial coordinate direction: f(x + e_i) = f(x). -/
def IsOnePeriodic {alpha : Type*} (f : Space -> alpha) : Prop :=
  forall (x : Space) (i : Fin 3), f (x + unitCoord i) = f x

/-- Initial velocity condition on R^3:
    Smooth (C^inf), divergence-free, and rapid polynomial decay of all derivatives (Clay condition 4). -/
structure InitialDataR3 (u0 : Space -> Space) : Prop where
  smooth : ContDiff Real smoothOrder u0
  div_free : forall x, divergence u0 x = 0
  decay : forall (m : Nat) (K : Real), Exists (fun C : Real => forall x,
    norm (iteratedFDeriv Real m u0 x) <= C / (1 + norm x) ^ K)

/-- Force condition on R^3:
    Smooth on R^3 x [0, inf) and rapid polynomial decay in space and time of all derivatives (Clay condition 5). -/
structure ForceDataR3 (f : Space -> Real -> Space) : Prop where
  smooth : ContDiffOn Real smoothOrder (Function.uncurry f) (Set.prod Set.univ (Set.Ici 0))
  decay : forall (m : Nat) (K : Real), Exists (fun C : Real => forall x, forall t, t >= 0 ->
    norm (iteratedFDerivWithin Real m (Function.uncurry f) (Set.prod Set.univ (Set.Ici 0)) (x, t)) <= C / (1 + norm x + t) ^ K)

/-- Smooth, physically reasonable solution on R^3 (Clay conditions 1, 2, 3, 6, 7). -/
structure SmoothSolutionR3 (nu : Real) (u0 : Space -> Space) (f : Space -> Real -> Space)
    (v : Space -> Real -> Space) (p : Space -> Real -> Real) : Prop where
  navier_stokes : forall x, forall t, t >= 0 ->
    derivWithin (fun s => v x s) (Set.Ici 0) t + fderiv Real (fun y => v y t) x (v x t) =
      HSMul.hSMul nu (Laplacian.laplacian (fun y => v y t) x) - gradient (fun y => p y t) x + f x t
  div_free : forall x, forall t, t >= 0 -> divergence (fun y => v y t) x = 0
  initial_condition : forall x, v x 0 = u0 x
  velocity_smooth : ContDiffOn Real smoothOrder (Function.uncurry v) (Set.prod Set.univ (Set.Ici 0))
  pressure_smooth : ContDiffOn Real smoothOrder (Function.uncurry p) (Set.prod Set.univ (Set.Ici 0))
  integrable : forall t, t >= 0 -> MeasureTheory.MemLp (fun y => norm (v y t)) 2
  globally_bounded_energy : Exists (fun E : Real => forall t, t >= 0 ->
    (MeasureTheory.integral MeasureTheory.volume (fun x : Space => (norm (v x t)) ^ 2)) < E)

/-- Official Clay Alternative (C): Breakdown of Navier-Stokes solutions on R^3. -/
def ClayAlternativeC : Prop :=
  forall (nu : Real), nu > 0 ->
    Exists (fun u0 : Space -> Space =>
      Exists (fun f : Space -> Real -> Space =>
        And (InitialDataR3 u0)
          (And (ForceDataR3 f)
            (Not (Exists (fun v : Space -> Real -> Space =>
              Exists (fun p : Space -> Real -> Real =>
                SmoothSolutionR3 nu u0 f v p)))))))

/-- Initial velocity condition on R^3/Z^3 (periodic torus):
    Smooth (C^inf), divergence-free, and 1-periodic in each spatial coordinate (Clay condition 8). -/
structure InitialDataPeriodic (u0 : Space -> Space) : Prop where
  smooth : ContDiff Real smoothOrder u0
  div_free : forall x, divergence u0 x = 0
  periodic : IsOnePeriodic u0

/-- Force condition on R^3/Z^3 (periodic torus):
    Smooth on R^3 x [0, inf), 1-periodic in space, and rapid polynomial decay in time (Clay conditions 8, 9). -/
structure ForceDataPeriodic (f : Space -> Real -> Space) : Prop where
  smooth : ContDiffOn Real smoothOrder (Function.uncurry f) (Set.prod Set.univ (Set.Ici 0))
  periodic : forall t, t >= 0 -> IsOnePeriodic (fun y => f y t)
  decay : forall (m : Nat) (K : Real), Exists (fun C : Real => forall x, forall t, t >= 0 ->
    norm (iteratedFDerivWithin Real m (Function.uncurry f) (Set.prod Set.univ (Set.Ici 0)) (x, t)) <= C / (1 + t) ^ K)

/-- Smooth, physically reasonable solution on R^3/Z^3 (Clay conditions 1, 2, 3, 10, 11 and Errata). -/
structure SmoothSolutionPeriodic (nu : Real) (u0 : Space -> Space) (f : Space -> Real -> Space)
    (v : Space -> Real -> Space) (p : Space -> Real -> Real) : Prop where
  navier_stokes : forall x, forall t, t >= 0 ->
    derivWithin (fun s => v x s) (Set.Ici 0) t + fderiv Real (fun y => v y t) x (v x t) =
      HSMul.hSMul nu (Laplacian.laplacian (fun y => v y t) x) - gradient (fun y => p y t) x + f x t
  div_free : forall x, forall t, t >= 0 -> divergence (fun y => v y t) x = 0
  initial_condition : forall x, v x 0 = u0 x
  velocity_smooth : ContDiffOn Real smoothOrder (Function.uncurry v) (Set.prod Set.univ (Set.Ici 0))
  pressure_smooth : ContDiffOn Real smoothOrder (Function.uncurry p) (Set.prod Set.univ (Set.Ici 0))
  periodic_velocity : forall t, t >= 0 -> IsOnePeriodic (fun y => v y t)
  periodic_pressure : forall t, t >= 0 -> IsOnePeriodic (fun y => p y t)

/-- Official Clay Alternative (D): Breakdown of Navier-Stokes solutions on R^3/Z^3. -/
def ClayAlternativeD : Prop :=
  forall (nu : Real), nu > 0 ->
    Exists (fun u0 : Space -> Space =>
      Exists (fun f : Space -> Real -> Space =>
        And (InitialDataPeriodic u0)
          (And (ForceDataPeriodic f)
            (Not (Exists (fun v : Space -> Real -> Space =>
              Exists (fun p : Space -> Real -> Real =>
                SmoothSolutionPeriodic nu u0 f v p)))))))

end

end SQV.ClaySpec
