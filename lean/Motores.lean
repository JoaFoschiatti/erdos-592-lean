import Std

/-!
# Máquinas deterministas sobre tres letras

Los estados pueden ser de cualquier tipo. El formato de ejecución es
una tabla de índices naturales. Cada tabla calculada se comprueba
contra la máquina que representa antes de poder utilizarse.
-/
namespace Particion592.Verificador

abbrev Palabra := List Nat
def Letra (k : Nat) := 1≤k ∧ k≤3
def Valida (w : Palabra) := ∀ k ∈ w, Letra k

structure Motor (Q : Type) where
  inicio : Q
  lee : Q → Nat → Q
  fin : Q → Bool

variable {Q R : Type} {p : Motor Q} {q : Motor R} {u v w : Palabra} {k : Nat}

theorem Valida.partir (h : Valida (k::w)) : Letra k ∧ Valida w := List.forall_mem_cons.mp h
theorem Valida.anexar (a : Valida u) (b : Valida v) : Valida (u++v) :=
  fun _ h => (List.mem_append.mp h).elim (a _) (b _)
theorem Valida.girar (h : Valida w) : Valida w.reverse :=
  fun _ m => h _ (List.mem_reverse.mp m)

def Motor.corre (p : Motor Q) (q : Q) (w : Palabra) : Q := w.foldl p.lee q
def Motor.dice (p : Motor Q) (w : Palabra) : Bool := p.fin (p.corre p.inicio w)

theorem Motor.corre_cons (p : Motor Q) (q : Q) (k : Nat) (w : Palabra) :
    p.corre q (k::w) = p.corre (p.lee q k) w := rfl

theorem Motor.corre_append (p : Motor Q) (q : Q) (u v : Palabra) :
    p.corre q (u++v)=p.corre (p.corre q u) v := List.foldl_append

theorem Motor.simula (p : Motor Q) (q : Motor R) (v : Q → R → Prop)
    (h : v p.inicio q.inicio)
    (m : ∀ i j, v i j → ∀ k, Letra k → v (p.lee i k) (q.lee j k))
    (f : ∀ i j, v i j → p.fin i=q.fin j)
    (g : Valida w) : p.dice w=q.dice w := by
  suffices ∀ i j, v i j → v (p.corre i w) (q.corre j w) from f _ _ (this _ _ h)
  induction w with
  | nil => exact fun _ _ e => e
  | cons a w ih => exact fun _ _ e => ih g.partir.2 _ _ (m _ _ e _ g.partir.1)

structure Fila where
  uno : Nat
  dos : Nat
  tres : Nat
  final : Bool
  deriving BEq, Hashable, Inhabited, Repr

@[inline] def Fila.paso (r : Fila) (k : Nat) : Nat :=
  if k=1 then r.uno else if k=2 then r.dos else r.tres

@[inline] def Fila.cambia (r : Fila) (p : Nat → Nat) : Fila :=
  ⟨p r.uno,p r.dos,p r.tres,r.final⟩

abbrev AF := Array Fila

@[inline] def fila (d : AF) (i : Nat) := d[i]?.getD ⟨0,0,0,false⟩
@[inline] def paso (d : AF) (i k : Nat) := (fila d i).paso k
@[inline] def motor (d : AF) : Motor Nat := ⟨0,paso d,fun i => (fila d i).final⟩
@[inline] def acepta (d : AF) (w : Palabra) := (motor d).dice w

def vacio (d : AF) : Bool := d.all (fun r => !r.final)

theorem vacio_no {d : AF} (e : vacio d) (w : Palabra) : acepta d w=false := by
  unfold acepta Motor.dice
  generalize (motor d).corre (motor d).inicio w = i
  change (fila d i).final=false
  unfold fila
  cases h : d[i]? with
  | none => rfl
  | some z =>
    have m := Array.mem_of_getElem? h
    simpa using (Array.all_eq_true_iff_forall_mem.mp e _ m)

def tresLetras (p : Nat → Bool) := p 1 && p 2 && p 3

theorem tres_son {f : Nat → Bool} (u : tresLetras f) (h : Letra k) : f k := by
  simp only [tresLetras,Bool.and_eq_true] at u
  unfold Letra at h
  have e : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases e with rfl|rfl|rfl
  · exact u.1.1
  · exact u.1.2
  exact u.2

def todos (n : Nat) (p : Nat → Bool) :=
  (Array.range n).all p

theorem todos_valen {n : Nat} {f : Nat → Bool} (h : todos n f) (u : k<n) : f k :=
  Array.all_eq_true_iff_forall_mem.mp h _ (Array.mem_range.mpr u)

structure Tabla (Q : Type) where
  claves : Array Q
  datos : AF

@[inline] def Tabla.clave (t : Tabla Q) (i : Nat) (z : Q) : Q := t.claves[i]?.getD z

def refleja [BEq Q] (p : Motor Q) (t : Tabla Q) : Bool :=
  let q := fun i => t.clave i p.inicio
  0 < t.datos.size && q 0 == p.inicio &&
    todos t.datos.size (fun i =>
      (fila t.datos i).final == p.fin (q i) &&
      tresLetras (fun k => let j := paso t.datos i k
        j < t.datos.size && q j == p.lee (q i) k))

theorem refleja_bien [BEq Q] [LawfulBEq Q] {t : Tabla Q}
    (u : refleja p t) (v : Valida w) : acepta t.datos w=p.dice w := by
  simp only [refleja,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at u
  apply Motor.simula _ _ (fun i z => i<t.datos.size ∧ t.clave i p.inicio=z) u.1 _ _ v
  · rintro i _ ⟨hi,rfl⟩ k hk
    have a := tres_son (Bool.and_eq_true_iff.mp (todos_valen u.2 hi)).2 hk
    simpa only [motor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using a
  rintro i _ ⟨hi,rfl⟩
  exact eq_of_beq (Bool.and_eq_true_iff.mp (todos_valen u.2 hi)).1

end Particion592.Verificador
#print axioms Particion592.Verificador.refleja_bien
