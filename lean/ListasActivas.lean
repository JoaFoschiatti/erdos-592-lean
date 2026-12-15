import Reservas
import Hileras
import Listas

/-!
# Una consulta especial y una consulta de repetición

x es un ultrafiltro de índice n, esto es, un estado de grado n+1.
Una entrada de índice j+1 deja un estado de índice j. Sus posteriores
localizaciones tienen menos altura. Las solicitudes en espera y las
condiciones sobre el valor completo se pueden conservar a la vez.
-/
noncomputable section
open Set Filter Ordinal
namespace Particion592.Interaccion
open Proyecciones

variable {Q A B : Type} {T : Arbol Q A} {μ : Ultrafilter A} {n j k : ℕ}

/-- Árbol de entradas provisto de una terminación sin marcas. -/
structure Cierre (T : Arbol Q A) (B : Type) where
  fin : Q → B
  descenso : ∀ q v, ∀ᶠ p in T.base q v, T.altura p < T.altura q

def volver (T : Arbol Q A) (μ : Ultrafilter A) (h : j≤n) : X T μ n → X T μ j :=
  (Ruta.hay T μ h).choose

theorem ruta (T : Arbol Q A) (μ : Ultrafilter A) (h : j≤n) :
    ∃ g, Ruta T μ (volver T μ h) g := (Ruta.hay T μ h).choose_spec

def medir (x : Estado T μ n) (h : j≤n) := x.map (volver T μ h)

theorem medir_refl (x : Estado T μ n) : medir x (le_refl n) = x := by
  obtain ⟨_,r⟩ := ruta T μ (le_refl n)
  rw [medir,(r.unica (.misma n)).1,Ultrafilter.map_id]

theorem medir_dos (x : Estado T μ n) (h : j≤n) (g : k≤j) :
    medir (medir x h) g = medir x (g.trans h) := by
  obtain ⟨_,r⟩ := ruta T μ h
  obtain ⟨_,t⟩ := ruta T μ g
  obtain ⟨_,u⟩ := ruta T μ (g.trans h)
  rw [medir,medir,Ultrafilter.map_map,((t.despues r).unica u).1]
  rfl

theorem medir_una (x : Estado T μ n) (h : j+1≤n) :
    x.map (proy ∘ volver T μ h) = medir x (Nat.le_of_succ_le h) := by
  obtain ⟨_,r⟩ := ruta T μ h
  obtain ⟨_,u⟩ := ruta T μ (Nat.le_of_succ_le h)
  have z := (Ruta.paso (Ruta.misma (T:=T) (μ:=μ) j)).despues r
  exact congrArg (x.map) (z.unica u).1

def terminado (C : Cierre T B) (x : Estado T μ n) := x.map (C.fin ∘ lugar)

theorem termino_cambia (C : Cierre T B) (x : Estado T μ n) (g : j≤n) :
    terminado C (medir x g) = terminado C x := by
  obtain ⟨_,r⟩ := ruta T μ g
  unfold terminado medir
  rw [Ultrafilter.map_map]
  apply congrArg (x.map)
  funext y
  simp only [Function.comp_apply,r.localizacion]

def activo (x : Estado T μ n) := fuerte x (↑n+1)

def debajo (x : Estado T μ n) (r : O) := ∀ᶠ y : X T μ n in x, T.altura (lugar y) < r

def real (y : X T μ (j+1)) (v : A) :=
  activo (hijo y v) ∧ debajo (hijo y v) (T.altura (lugar y))

theorem real_de (C : Cierre T B) {y : X T μ (j+1)} {v : A}
    (h : Bueno y v (↑j+1)) : real y v := by
  refine ⟨h.2.1,?_⟩
  have t := map_le_iff_le_comap.mpr h.2.2
  exact t (C.descenso (lugar y) v)

variable {x : Estado T μ n} {C : Cierre T B} {r : O}

theorem especial_permite (C : Cierre T B) (hx : activo x) (g : j+1 ≤ n)
    {P : Set (X T μ j)} (hP : P ∈ medir x (Nat.le_of_succ_le g)) :
    ∀ᶠ y in medir x g, ∀ᶠ v in μ, real y v ∧ P ∈ hijo y v := by
  have lt : (j:O)+1 < n+1 :=
    by
      rw [← Nat.cast_succ,← Nat.cast_succ]
      exact Nat.cast_lt.mpr (Nat.lt_succ_of_le g)
  obtain ⟨_,t⟩ := ruta T μ g
  rw [← medir_una x g] at hP
  filter_upwards [especial t hx lt hP univ_mem] with y hy
  filter_upwards [hy.2] with v hv
  exact ⟨real_de C ⟨hv.1,hv.2.1,hv.2.2.2⟩,hv.2.2.1⟩

def repeticion (x : Estado T μ n) : Filter (X T μ (n+1)) :=
  Partidas.respuestas x proy media (fun y => (torre T μ n).fuerza y (↑n+1))

theorem repite_permite (C : Cierre T B) (d : debajo x r) {P : Set (X T μ n)} (hP : P ∈ x) :
    ∀ᶠ y in repeticion x, T.altura (lugar y) < r ∧
      ∀ᶠ v in μ, real y v ∧ P ∈ hijo y v := by
  refine ⟨_,inter_mem hP d,?_⟩
  rintro y ⟨ad,loc,sig⟩
  refine ⟨loc.2,?_⟩
  have e : ∀ᶠ v in μ, P ∈ hijo y v :=
    (show P ∈ media y from mem_of_superset (show P ∩ {y | T.altura (lugar y) < r} ∈ media y from sig) inter_subset_left)
  have f : ∀ᶠ v in μ, fuerte (hijo y v) (↑n+1) := ad
  filter_upwards [e,f,simultanea y,continua_en_cono y] with v hv p g t
  exact ⟨real_de C ⟨g,p,t⟩,hv⟩

namespace Cierre

def para_listas {e : O} [Nonempty A] (D : Modelos.Escalera e) :
    Cierre (arbolListas (B:=A) e D.cofinal) (D.Lista A) where
  fin := D.fin
  descenso q v := by
    refine ⟨0,?_⟩
    intro p hp
    have lt := D.baja _ p.property (D.queda le_rfl _) p.val.2
    refine lt.trans_le ?_
    have le : residuo D.f e (agregar q v) = alturaEntrada q := residuo_paso _ _ _ _ _
    change residuo D.f e p.val.1 ≤ alturaEntrada q
    rw [← le]
    rcases hp with ⟨eq,_⟩|⟨m,w,s,_,eq⟩
    · rw [eq]
    rw [eq,List.append_assoc]
    unfold residuo
    rw [List.foldl_append]
    exact D.queda (D.queda le_rfl (agregar q v)) _

end Cierre
end Particion592.Interaccion
#print axioms Particion592.Interaccion.especial_permite
#print axioms Particion592.Interaccion.repite_permite
#print axioms Particion592.Interaccion.Cierre.para_listas
