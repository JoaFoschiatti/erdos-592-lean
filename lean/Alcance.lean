import Columnas
import Recetas

/-!
# Extremos alcanzables en una lectura por tramos

El cálculo propone una tabla de pares alcanzables, la cual puede
contener pares adicionales. Se verifica que incluya todos los inicios y
esté cerrada para cada una de las tres letras. Con esto basta para
garantizar que el conjunto de destinos es una cota superior.
-/
namespace Particion592.Verificador

abbrev Pares := Tabla (Nat × Nat)

@[inline] def puntos (t : Pares) (j : Nat) := t.clave j (0,0)

def preliminar (a b : AF) (s : List Nat) :=
  explorar (doble a b (fun _ x => x)) 2000000 ⟨(s.map fun j => (j,0)).toArray,∅⟩ #[]

def bien (a b : AF) (s : List Nat) (t : Pares) : Bool :=
  let n := t.datos.size
  s.length ≤ n && s.zipIdx.all (fun x => puntos t x.2 == (x.1,0)) &&
    todos n (fun i => tresLetras fun k =>
      let j := paso t.datos i k
      let p := puntos t i
      j<n && puntos t j == (paso a p.1 k,paso b p.2 k))

def extremos (b : AF) (t : Pares) :=
  (((List.range t.datos.size).map (puntos t)).filter
    fun x => (fila b x.2).final).map Prod.fst |>.eraseDups

def destinos (a b : AF) (s : List Nat) : Option (List Nat) :=
  let t := preliminar a b s
  if bien a b s t then some (extremos b t) else none

variable {a b : AF} {s v : List Nat} {t : Pares} {i j : Nat} {w : Palabra}
  {d : Columnas} {u : Partes}

theorem empieza_bien (h : bien a b s t) (e : i ∈ s) :
    ∃ j<t.datos.size, puntos t j=(i,0) := by
  obtain ⟨x,_⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨n,g⟩ := Bool.and_eq_true_iff.mp x
  obtain ⟨j,b⟩ := List.mem_iff_get.mp e
  have q : (s.get j,j.val) ∈ s.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
    (by simp)
  refine ⟨j.val,Nat.lt_of_lt_of_le j.isLt (of_decide_eq_true n),?_⟩
  rw [← b]
  exact eq_of_beq (List.all_eq_true.mp g _ q)

theorem recorre_bien (h : bien a b s t) (v : Valida w) (e : i<t.datos.size) :
    ∃ j<t.datos.size, puntos t j =
      ((motor a).corre (puntos t i).1 w,(motor b).corre (puntos t i).2 w) := by
  induction w generalizing i with
  | nil => exact ⟨i,e,rfl⟩
  | cons k w ih =>
    have q := tres_son (todos_valen (Bool.and_eq_true_iff.mp h).2 e) v.partir.1
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at q
    obtain ⟨j,u,p⟩ := ih v.partir.2 q.1
    rw [q.2] at p
    exact ⟨j,u,p⟩

theorem extremos_bien (h : bien a b s t) (v : Valida w) (hw : acepta b w) (e : i ∈ s) :
    (motor a).corre i w ∈ extremos b t := by
  obtain ⟨j,u,q⟩ := empieza_bien h e
  obtain ⟨k,lk,wk⟩ := recorre_bien h v u
  rw [q] at wk
  rw [extremos,List.mem_eraseDups,List.mem_map]
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k,List.mem_range.mpr lk,wk⟩,hw⟩,rfl⟩

theorem destinos_bien (h : destinos a b s=some v) (g : Valida w)
    (hw : acepta b w) (e : i ∈ s) : (motor a).corre i w ∈ v := by
  unfold destinos at h
  dsimp only at h
  generalize preliminar a b s = t at h
  split at h
  · next y => cases h; exact extremos_bien y g hw e
  cases h

@[inline] def cambio (a : AF) (s : List Nat) := (s.map (fun j => paso a j 3)).eraseDups
@[inline] def finales (a : AF) (s : List Nat) := s.all fun j => (fila a j).final

def validaColumnas (a : AF) : Columnas → List Nat → Bool
  | [],_ => false
  | [b],s => ((destinos a b s).map (finales a)).getD false
  | b::c::l,s =>
    match destinos a b s with
    | none => false
    | some t => validaColumnas a (c::l) (cambio a t)

theorem validaColumnas_bien (h : validaColumnas a d s) (g : Admite d u) (e : i∈s) :
    (fila a ((motor a).corre i (junta u))).final := by
  induction d generalizing s i u with
  | nil => contradiction
  | cons b d ih =>
    cases u with
    | nil => exact False.elim g
    | cons w l =>
      obtain ⟨v,z,r⟩ := g
      cases d with
      | nil =>
        cases l with
        | cons => exact False.elim r
        | nil =>
          rw [validaColumnas] at h
          cases y : destinos a b s with
          | none => rw [y] at h;contradiction
          | some t =>
            rw [y] at h
            exact List.all_eq_true.mp (show finales a t from h) _ (destinos_bien y v z e)
      | cons c d =>
        have nz : l≠[] := fun eq => by subst l;exact r
        rw [validaColumnas] at h
        cases y : destinos a b s with
        | none => rw [y] at h;contradiction
        | some t =>
          rw [y] at h
          rw [junta_cons nz,Motor.corre_append,Motor.corre_cons]
          exact ih h r (List.mem_eraseDups.mpr (List.mem_map.mpr
            ⟨_,destinos_bien y v z e,rfl⟩))

def Lecturas.prueba (f : Lecturas) (d : Columnas) :=
  validaColumnas f.ab d [0] && validaColumnas f.ac d [0] && validaColumnas f.bc d [0]

theorem prueba_bien {P : Receta} {f : Lecturas}
    (e : tresMaquinas P=some f) (h : f.prueba d) (g : Admite d u) :
    Reflejo.tres P.perfil (junta u) := by
  obtain ⟨q,r⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp q
  exact tres_bien e g.valida (validaColumnas_bien l g List.mem_cons_self)
    (validaColumnas_bien t g List.mem_cons_self) (validaColumnas_bien r g List.mem_cons_self)

end Particion592.Verificador
#print axioms Particion592.Verificador.prueba_bien
