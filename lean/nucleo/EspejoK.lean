import PeticionesK

/-!
# Dos autómatas que leen en sentidos opuestos

El primer autómata avanza a lo largo de las filas de una matriz y el
segundo a lo largo de las columnas. Se puede intercambiar el orden de
dos desplazamientos por ejes distintos. El valor en la matriz después
de un paso horizontal coincide con el valor después del correspondiente
paso vertical.
-/
namespace Particion592.Nucleo

structure Eje where
  etiqueta : Nat → Nat
  marca : Nat → Bool
  ir : Nat → Nat → Nat

def Eje.corre (X : Eje) : Nat → List Nat → Nat
  | i,[] => i
  | i,k::s => X.corre (X.ir i k) s

variable {A : Mundo} {n i j a b : Nat} {x y : Eje} {v : Nat → Bool}
    {s t : List Nat}

structure EjeValido (A : Mundo) (n : Nat) (v : Nat → Bool) (X : Eje) : Prop where
  vacia : ∀ i<n, X.marca i → (X.etiqueta i).testBit 0=v i
  acota : ∀ i<n, ∀ h, 1≤h → h≤3 → X.ir i h<n
  trans : ∀ i<n, ∀ h, 1≤h → h≤3 → X.etiqueta (X.ir i h)=A.salto (X.etiqueta i) h
  fija : ∀ i<n, ∀ h, 1≤h → h≤3 → X.marca i → X.marca (X.ir i h)

structure Matriz (A : Mundo) (n : Nat) (v : Nat → Bool) (x y : Eje) : Prop where
  filas : EjeValido A n v x
  columnas : EjeValido A n v y
  mismo : ∀ i<n, ∀ h, 1≤h → h≤3 → v (x.ir i h)=v (y.ir i h)
  cruz : ∀ i<n, ∀ a, 1≤a → a≤3 → ∀ b, 1≤b → b≤3 →
    y.ir (x.ir i a) b=x.ir (y.ir i b) a

theorem ternaria_vuelta (g : ternaria s) : ternaria s.reverse :=
  fun _ h => g _ (List.mem_reverse.mp h)

theorem Eje.une (x : Eje) (i : Nat) (s t : List Nat) :
    x.corre i (s++t) = x.corre (x.corre i s) t := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih => exact ih _

theorem EjeValido.en_rango (e : EjeValido A n v x) (h : i<n) (p : ternaria s) :
    x.corre i s<n := by
  induction s generalizing i with
  | nil => exact h
  | cons a s ih =>
    obtain ⟨l,q⟩ := romper p
    exact ih (e.acota _ h _ l.1 l.2) q

theorem EjeValido.lectura (e : EjeValido A n v x) (h : i<n)
    (p : ternaria s) (u : x.marca i) : A.acepta (x.etiqueta i) s=v (x.corre i s) := by
  induction s generalizing i with
  | nil => exact e.vacia _ h u
  | cons a s ih =>
    obtain ⟨l,q⟩ := romper p
    rw [Mundo.acepta,← e.trans _ h _ l.1 l.2]
    exact ih (e.acota _ h _ l.1 l.2) q (e.fija _ h _ l.1 l.2 u)

theorem Matriz.mover (e : Matriz A n v x y) (h : i<n)
    (p : ternaria s) (lo : 1≤a) (hi : a≤3) :
    y.corre (x.ir i a) s=x.ir (y.corre i s) a := by
  induction s generalizing i with
  | nil => rfl
  | cons b s ih =>
    obtain ⟨l,q⟩ := romper p
    simp only [Eje.corre]
    rw [e.cruz _ h _ lo hi _ l.1 l.2]
    exact ih (e.columnas.acota _ h _ l.1 l.2) q

theorem Matriz.trasponer (e : Matriz A n v x y) (h : i<n) (p : ternaria s) :
    v (x.corre i s)=v (y.corre i s.reverse) := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨l,q⟩ := romper p
    simp only [List.reverse_cons,Eje.une,Eje.corre]
    rw [ih (e.filas.acota _ h _ l.1 l.2) q,e.mover h (ternaria_vuelta q) l.1 l.2]
    exact e.mismo _ (e.columnas.en_rango h (ternaria_vuelta q)) _ l.1 l.2

theorem Matriz.opuestos (e : Matriz A n v x y) (h : i<n)
    (u : x.marca i) (w : y.marca i) (p : ternaria s) :
    A.acepta (x.etiqueta i) s=A.acepta (y.etiqueta i) s.reverse := by
  rw [e.filas.lectura h p u,e.columnas.lectura h (ternaria_vuelta p) w]
  exact e.trasponer h p

end Particion592.Nucleo
#print axioms Particion592.Nucleo.Matriz.opuestos
