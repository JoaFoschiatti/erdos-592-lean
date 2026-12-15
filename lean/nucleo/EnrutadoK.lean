import RepetirK
namespace Particion592.Nucleo

structure Red where
  altura : Nat
  giros : List Giro

def Pertenencia (n w x y : Nat) :=
  ∀ i<n, ∃ j<n, fila n i y = fila n j (corte n w x)

def enviar (n w x : Nat) (r : Red) := corte n w (ruta n r.altura r.giros x)

def revisar (n w x y : Nat) (r : Red) :=
  w ≤ 1 <<< r.altura && enviar n w x r == y

theorem incluido {n w x y : Nat} {r : Red} (h : revisar n w x y r) :
    Pertenencia n w x y := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  rw [Nat.one_shiftLeft,decide_eq_true_eq] at u
  rw [← eq_of_beq v]
  exact fun _ hi => ruta_fila x r.giros hi u

end Particion592.Nucleo
