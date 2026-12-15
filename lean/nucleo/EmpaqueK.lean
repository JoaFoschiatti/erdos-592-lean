import ColumnasK
import EnrutadoK

/-!
# Campos de anchura fija

Los datos adicionales se colocan a la izquierda de la primera componente.
La componente más alta puede ocupar todas las cifras que se necesiten.
-/
namespace Particion592.Nucleo
variable {x y n i k j u v h m : Nat}

def pareja (w x y : Nat) := (x%2^w) ||| (y <<< w)
def empaquetar (n w x y : Nat) := corte n w x ||| subir n w y

theorem abajo (w x y : Nat) : pareja w x y % 2^w = x % 2^w := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [pareja,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases t : j<w
  · simp [t,show ¬j≥w by omega]
  simp [t]

theorem arriba (w x y : Nat) : pareja w x y >>> w = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [pareja,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,show ¬w+j<w by omega]

theorem juntar (w x : Nat) : pareja w x (x >>> w) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [pareja,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow]
  by_cases t : j<w
  · simp [t,show ¬j≥w by omega]
  simp [t,show j≥w by omega,Nat.add_sub_of_le (by omega : w≤j)]

theorem leer_empaque (hi : i<n) (w x y : Nat) :
    fila n i (empaquetar n w x y) = pareja w (fila n i x) (fila n i y) := by
  rw [empaquetar,leer_o hi,leer_corte hi,leer_subir hi,pareja]

def Contiene (n x y : Nat) :=
  ∀ i<n, ∃ j<n, fila n i y=fila n j x

def contiene (n w x y : Nat) (r : Red) :=
  corte n w x == x && revisar n w x y r

theorem contiene_bien {r : Red} (e : contiene n k x y r) :
    Contiene n x y := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  have p := incluido b
  unfold Pertenencia at p
  rw [eq_of_beq a] at p
  exact p

def direccion (m i t : Nat) := i ||| (t <<< m)

theorem baja_dir (hi : i<tam m) (t : Nat) : direccion m i t % 2^m = i := by
  rw [tam_eq] at hi
  have u := abajo m i t
  unfold pareja at u
  rwa [Nat.mod_eq_of_lt hi] at u

theorem alta_dir (hi : i<tam m) (t : Nat) : direccion m i t >>> m=t := by
  rw [tam_eq] at hi
  have u := arriba m i t
  unfold pareja at u
  rwa [Nat.mod_eq_of_lt hi] at u

theorem inferior_uno (x : Nat) : x &&& 1 = x%2 := Nat.and_two_pow_sub_one_eq_mod x 1

theorem leer_opcion (hi : i<n) (x y z : Nat) :
    fila n i (opcion x y z) = opcion (fila n i x) (fila n i y) (fila n i z) := by
  simp only [opcion,leer_xor hi,leer_y hi]

theorem elegir_tramo (hi : i<n) {h w : Nat} (hw : w≤2^h) (b x y : Nat) :
    fila n i (corte n w (opcion (repetir n b h) x y)) =
      if b.testBit i then fila n i x % 2^w else fila n i y % 2^w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [leer_corte hi,Nat.testBit_mod_two_pow,cifra hi,opcion_cifra,bit_repetido _ hi]
  by_cases e : j<w
  · have g := Nat.lt_of_lt_of_le e hw
    split <;> simp_all [cifra hi,Nat.testBit_mod_two_pow]
  cases p : b.testBit i <;> simp [e,Nat.testBit_mod_two_pow]

end Particion592.Nucleo
#print axioms Particion592.Nucleo.elegir_tramo
