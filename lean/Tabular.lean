import Motores

/-!
# Tabular y minimizar con comprobaciones de simulación

La búsqueda en anchura y la partición por firmas producen candidatos.
El teorema solo utiliza los controles de la simulación. Una colisión o
un límite de recursos jamás puede servir como prueba de cobertura.
-/
namespace Particion592.Verificador
open Std

variable {Q : Type} {p : Motor Q} {d e : AF} {w : Palabra}

structure Numeros (Q : Type) [BEq Q] [Hashable Q] where
  v : Array Q
  a : HashMap Q Nat

@[inline] def Numeros.agregar [BEq Q] [Hashable Q] (m : Numeros Q) (x : Q) :
    Nat × Numeros Q :=
  match m.a[x]? with
  | some i => (i,m)
  | none =>
    let i := m.v.size
    (i,⟨m.v.push x, m.a.insert x i⟩)

def explorar [BEq Q] [Hashable Q] (p : Motor Q) :
    Nat → Numeros Q → AF → Tabla Q
  | 0,m,d => ⟨m.v,d⟩
  | k+1,m,d =>
    if h : d.size < m.v.size then
      let q := m.v[d.size]
      let (a,m) := m.agregar (p.lee q 1)
      let (b,m) := m.agregar (p.lee q 2)
      let (c,m) := m.agregar (p.lee q 3)
      explorar p k m (d.push ⟨a,b,c,p.fin q⟩)
    else ⟨m.v,d⟩

def comparar [BEq Q] (p : Motor Q) (t : Tabla Q) :=
  if refleja p t then some t.datos else none

def tabular [BEq Q] [Hashable Q] (p : Motor Q) : Option AF :=
  let t := explorar p 2000000 ⟨#[p.inicio],(∅ : HashMap Q Nat).insert p.inicio 0⟩ #[]
  comparar p t

theorem tabular_bien [BEq Q] [Hashable Q] [LawfulBEq Q]
    (h : tabular p=some d) (v : Valida w) : acepta d w = p.dice w := by
  unfold tabular at h
  dsimp only at h
  generalize explorar p _ _ _ = t at h
  unfold comparar at h
  split at h
  · cases h
    exact refleja_bien ‹_› v
  contradiction

structure Particion where
  clase : Array Nat
  tabla : AF

@[inline] def imagen (m : Array Nat) (i : Nat) := m[i]?.getD 0

def pasoClases (d : AF) (π : Array Nat) : Particion := Id.run do
  let mut m : Numeros Fila := ⟨#[],∅⟩
  let mut c := Array.emptyWithCapacity d.size
  for r in d do
    let (j,t) := m.agregar (r.cambia (imagen π))
    m := t
    c := c.push j
  return ⟨c,m.v⟩

def refina (d : AF) : Nat → Particion → Particion
  | 0,z => z
  | k+1,z =>
    let t := pasoClases d z.clase
    if t.tabla.size = z.tabla.size then t else refina d k t

def homomorfismo (d : AF) (q : Particion) : Bool :=
  let e := q.tabla
  let f := imagen q.clase
  0 < d.size && f 0 == 0 && todos d.size (fun i =>
    let x := fila d i
    let y := fila e (f i)
    x.final == y.final && tresLetras (fun k =>
       let j := x.paso k
       j < d.size && f j == y.paso k))

def minimizar (d : AF) : Option AF :=
  let q := refina d (d.size+1) ⟨#[],#[]⟩
  if homomorfismo d q then some q.tabla else none

theorem homomorfismo_bien {q : Particion}
    (h : homomorfismo d q) (v : Valida w) : acepta d w=acepta q.tabla w := by
  simp only [homomorfismo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  apply Motor.simula _ _ (fun i j => i<d.size ∧ imagen q.clase i=j) h.1 _ _ v
  · rintro i _ ⟨hi,rfl⟩ k hk
    have y := tres_son (Bool.and_eq_true_iff.mp (todos_valen h.2 hi)).2 hk
    simpa only [motor,paso,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using y
  rintro i _ ⟨hi,rfl⟩
  exact eq_of_beq (Bool.and_eq_true_iff.mp (todos_valen h.2 hi)).1

theorem minimizar_bien (h : minimizar d=some e) (v : Valida w) : acepta e w=acepta d w := by
  unfold minimizar at h
  dsimp only at h
  split at h
  · cases h
    exact (homomorfismo_bien ‹_› v).symm
  contradiction

def compilar [BEq Q] [Hashable Q] (p : Motor Q) : Option AF :=
  (tabular p).bind minimizar

theorem compilar_bien [BEq Q] [Hashable Q] [LawfulBEq Q]
    (h : compilar p=some d) (v : Valida w) : acepta d w=p.dice w := by
  obtain ⟨t,r,f⟩ := Option.bind_eq_some_iff.mp h
  exact (minimizar_bien f v).trans (tabular_bien r v)

def doble (x y : AF) (f : Bool → Bool → Bool) : Motor (Nat × Nat) :=
  ⟨(0,0),fun p i => (paso x p.1 i,paso y p.2 i),
    fun p => f (fila x p.1).final (fila y p.2).final⟩

def producto (x y : AF) (f : Bool → Bool → Bool) := compilar (doble x y f)

theorem doble_bien (x y : AF) (f : Bool → Bool → Bool) (w : Palabra) :
    (doble x y f).dice w=f (acepta x w) (acepta y w) := by
  have g (w : Palabra) (i j : Nat) : (doble x y f).corre (i,j) w=
      ((motor x).corre i w,(motor y).corre j w) := by
    induction w generalizing i j with
    | nil => rfl
    | cons a t ih => exact ih (paso x i a) (paso y j a)
  exact congrArg (doble x y f).fin (g w 0 0)

theorem producto_bien {x y : AF} {f : Bool → Bool → Bool}
    (h : producto x y f=some d) (v : Valida w) :
    acepta d w=f (acepta x w) (acepta y w) :=
  (compilar_bien h v).trans (doble_bien x y f w)

def resta (x y : AF) := producto x y (fun a b => a && !b)
def comun (x y : AF) := producto x y (fun a b => a && b)
def reunion (x y : AF) := producto x y (fun a b => a || b)

theorem resta_bien {x y : AF} (h : resta x y=some d) (v : Valida w) :
    acepta d w = (acepta x w && !acepta y w) := producto_bien h v

theorem comun_bien {x y : AF} (h : comun x y=some d) (v : Valida w) :
    acepta d w = (acepta x w && acepta y w) := producto_bien h v

theorem reunion_bien {x y : AF} (h : reunion x y=some d) (v : Valida w) :
    acepta d w = (acepta x w || acepta y w) := producto_bien h v

end Particion592.Verificador
#print axioms Particion592.Verificador.producto_bien
