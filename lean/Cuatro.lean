import Negativo

/-!
# Cuatro o más sumandos en el exponente superior

El primer bloque admite un prefijo ordinal arbitrario. Se separan los
últimos cuatro términos individuales, contando los coeficientes.
Se usa el patrón de bandas 11421, 1323 sin comparar prioridades.
-/
noncomputable section
open Set Ordinal Particion592.Cronologia
open scoped Ordinal
namespace Particion592.Rangos
universe w
namespace Cuatro
variable {a b c d γ θ κ : O.{w}} {g : Saltos.{w}} {f : Descenso.{w}}

/-- Se introduce la frontera que sigue a las del descenso inicial. -/
def extender (g : Saltos.{w}) (f : Descenso.{w}) (a : O.{w}) : Descenso.{w} where
  paso t n := if a < t then a + g.baja (t-a) n else f.paso t n
  menor t h n := by
    split
    next l =>
      have e := Ordinal.add_sub_cancel_of_le l.le
      have p : 0 < t-a := (add_lt_add_iff_left a).mp (by rwa [add_zero,e])
      have k := (add_lt_add_iff_left a).mpr (g.menor _ p n)
      rwa [e] at k
    next => exact f.menor _ h _

theorem extender_cofinal (u : Abundante g γ) (v : Cofinal f γ) (a : O.{w}) :
    Cofinal (extender g f a) γ := by
  intro t ht h i hi n
  by_cases l : a < t
  · obtain ⟨m,hm,k⟩ := cofinal_desde u l h ht i hi n
    exact ⟨m,hm,by simpa [extender,l] using k⟩
  obtain ⟨m,hm,k⟩ := v t ht h i hi n
  exact ⟨m,hm,by simpa [extender,l] using k⟩

theorem respeta_bajo (u : Respeta f θ κ) (l : θ+κ ≤ a) (g : Saltos.{w}) :
    Respeta (extender g f a) θ κ := by
  intro i hi lim
  have e := u i hi lim
  have q : θ+i ≤ a := (add_le_add_right hi _).trans l
  simpa [extender,not_lt_of_ge q] using e

theorem respeta_alto (g : Saltos.{w}) (f : Descenso.{w}) (a d : O.{w}) :
    Respeta (extender g f a) a d := by
  intro t _ hl
  have pos : 0 < t := lt_of_le_of_ne zero_le hl.1.symm
  refine ⟨limite_suma hl _,fun n => ⟨g.baja t n,g.menor t pos n,?_⟩⟩
  have l : a < a+t := lt_add_of_pos_right _ pos
  simp [extender,l]

theorem existe (num : Numerable (a+b+c+d)) :
    ∃ f : Descenso.{w}, Respeta f a b ∧ Respeta f (a+b) c ∧ Respeta f (a+b+c) d ∧
      Cofinal f (a+b+c+d) := by
  obtain ⟨g,hg⟩ := saltos_suficientes num
  let f := g.enBandas a (a+b)
  exact ⟨extender g f (a+b+c),respeta_bajo (g.respeta_mediana a b) le_self_add g,
    respeta_bajo (g.respeta_ultima a b c) le_rfl g,respeta_alto g f _ _,
    extender_cofinal hg (cofinal_en_bandas hg _ _) _⟩

private theorem hasta_tres (a b r : O.{w}) : (escalaTres a b).grado r ≤ 3 := by
  simp only [escalaTres];split <;> first | decide | (split <;> decide)

def cuatro (a b c : O.{w}) : Escala.{w} where
  grado t := if a+b+c < t then 4 else (escalaTres a b).grado t
  positivo t := by
    split
    · decide
    · exact (escalaTres a b).positivo _
  mono := by
    intro i j h
    dsimp
    by_cases u : a+b+c < i
    · simp only [u,u.trans_le h,↓reduceIte,le_refl]
    simp only [u,↓reduceIte]
    split
    · exact (hasta_tres _ _ _).trans (by decide)
    · exact (escalaTres a b).mono h

theorem segunda (a b c : O.{w}) : Banda (cuatro a b c) a b 2 := by
  intro t ht le
  have l : a+t ≤ a+b+c := (add_le_add_right le _).trans le_self_add
  simp only [cuatro,not_lt_of_ge l,↓reduceIte]
  exact banda2 a b t ht le

theorem tercera (a b c : O.{w}) : Banda (cuatro a b c) (a+b) c 3 := by
  intro t ht le
  have l : a+b+t ≤ a+b+c := add_le_add_right le _
  simp only [cuatro,not_lt_of_ge l,↓reduceIte]
  exact banda3 a b c t ht le

theorem cuarta (a b c d : O.{w}) : Banda (cuatro a b c) (a+b+c) d 4 := by
  intro t ht _
  simp [cuatro,lt_add_of_pos_right (a+b+c) ht]

theorem base (f : Descenso.{w}) (a b c : O.{w}) {n : ℕ} (h : n ≤ 3) :
    Pide f (cuatro a b c) a (Cortes 3) (varias n) := by
  have reg := valores_correctos f (cuatro a b c) a
  have l : a ≤ a+b+c := le_self_add.trans le_self_add
  have eq : (cuatro a b c).grado a = 1 := by simp [cuatro,escalaTres,not_lt_of_ge l]
  rw [eq] at reg
  exact fun _ inc t => obtener_bajo reg inc t h

abbrev segundoNivel (f : Descenso.{w}) (a b : O.{w}) := Reunir f a (Cortes 3) b 2
abbrev tercerNivel (f : Descenso.{w}) (a b c : O.{w}) :=
  Reunir f (a+b) (segundoNivel f a b) c 3
abbrev cuartoNivel (f : Descenso.{w}) (a b c d : O.{w}) :=
  Reunir f (a+b+c) (tercerNivel f a b c) d 2

def orden3 (l : List (List ℕ)) := listaMetas 3 false (l.map capa)
def orden4 (l : List (List (List ℕ))) := listaMetas 4 false (l.map orden3)
def valida2 (l : List ℕ) := decide (l.length≤2) && l.all (· ≤ 3)
def valida3 (l : List (List ℕ)) := decide (l.length≤3) && l.all valida2
def valida4 (l : List (List (List ℕ))) := decide (l.length≤2) && l.all valida3

theorem encaje (h : Respeta f a b) (k : Respeta f (a+b) c) (r : Respeta f (a+b+c) d)
    (l : List (List (List ℕ))) (ok : valida4 l=true) :
    Pide f (cuatro a b c) (a+b+c+d) (cuartoNivel f a b c d) (orden4 l) := by
  have z : ∀ s, valida2 s=true →
      Pide f (cuatro a b c) (a+b) (segundoNivel f a b) (capa s) := by
    intro s hs
    simp only [valida2,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
    unfold capa segundoNivel
    apply pedir_hasta h (segunda _ _ _) _
      (base f a b c (n:=0) (by decide)) (by simpa using hs.1)
    rintro _ t
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp t
    exact base f _ _ _ (hs.2 _ hn)
  have y : ∀ s, valida3 s=true →
      Pide f (cuatro a b c) (a+b+c) (tercerNivel f a b c) (orden3 s) := by
    intro s hs
    simp only [valida3,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
    unfold orden3 tercerNivel
    apply pedir_hasta k (tercera _ _ _) _ (z [] (by decide)) (by simpa using hs.1)
    rintro _ t
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp t
    exact z _ (hs.2 _ hn)
  simp only [valida4,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  unfold orden4 cuartoNivel
  apply pedir_hasta r (cuarta _ _ _ _) _ (y [] (by decide)) (by simpa using ok.1)
  rintro _ t
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp t
  exact y _ (ok.2 _ hn)

def izquierda := [[[3]],[[1,2]]]
def derecha := [[[2],[1,1],[1]]]

theorem x4 : Suficiente cuarto 6 0 (orden4 izquierda) := by
  refine ⟨by decide,?_⟩
  intro v h
  change (separar 4 false (varias 3)
    (separar 2 false (varias 1) (varias 2))).acepta v at h
  obtain ⟨l,z,r,rfl,hl,hr,hz,_⟩ := desunir h (by decide) (by decide)
  obtain ⟨x,y,rfl,hx,hy⟩ := tres_cortes hl
  obtain ⟨l,t,r,rfl,h1,h2,ht,_⟩ := desunir hr (by decide) (by decide)
  obtain rfl := una_corte h1
  obtain ⟨u,rfl,hu⟩ := dos_cortes h2
  simp [Coincide,nivelesPar,ordenPar,pos,cuarto,Patron.banda,leer,List.range_succ,hx,hy,hz,ht,hu]

theorem y4 : Suficiente cuarto 6 1 (orden4 derecha) := by
  refine ⟨by decide,?_⟩
  intro v h
  change (separar 3 false (varias 2)
    (separar 3 false (separar 2 false (varias 1) (varias 1)) (varias 1))).acepta v at h
  obtain ⟨l,z,r,rfl,hl,hr,hz,_⟩ := desunir h (by decide) (by decide)
  obtain ⟨x,rfl,hx⟩ := dos_cortes hl
  obtain ⟨l,t,r,rfl,h1,h2,ht,_⟩ := desunir hr (by decide) (by decide)
  obtain rfl := una_corte h2
  obtain ⟨a,u,b,rfl,ha,hb,hu,_⟩ := desunir h1 (by decide) (by decide)
  obtain rfl := una_corte ha
  obtain rfl := una_corte hb
  simp [Coincide,nivelesPar,ordenPar,pos,cuarto,Patron.banda,leer,List.range_succ,hx,hz,ht,hu]

theorem formato4 : Formato cuarto 6 := by unfold Formato;decide

theorem resultado (num : Numerable (a+b+c+d)) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (b2 : ∀ i < a, i+b≤a) (b3 : ∀ i < a+b, i+c≤a+b)
    (b4 : ∀ i < a+b+c, i+d≤a+b+c) : Falla (H (a+b+c+d)) := by
  obtain ⟨f,p,q,r,cof⟩ := existe num
  have u := perdida_cortes ha (by decide : 0<3) (bosque_codigos f a)
  have v := reunir_en_banda p ha hb b2 u 1
  have w := reunir_en_banda q (add_pos_of_right hb _) hc b3 v 2
  have j := reunir_en_banda r (add_pos_of_right hc _) hd b4 w 1
  have e : (cuatro a b c).grado (a+b+c+d) < cuarto.banda 0 := by
    rw [cuarta a b c d _ hd le_rfl]
    decide
  exact falla_general formato4 x4 y4 noTrianguloCuarto (copia_fisica cof le_rfl)
    (add_pos_of_right hd _) e j (encaje p q r izquierda (by decide))
      (encaje p q r derecha (by decide))

end Cuatro

/-- Si la suma en el exponente superior tiene al menos cuatro términos,
basta conocer los cuatro últimos y una cota de numerabilidad. -/
theorem negativo_cuatro (τ ξ η ζ υ : Ordinal.{w}) (p : η ≤ ξ) (q : ζ ≤ η) (r : υ ≤ ζ)
    (num : Numerable (τ+ω^ξ+ω^η+ω^ζ+ω^υ)) :
    Falla (ω^(ω^(τ+ω^ξ+ω^η+ω^ζ+ω^υ))) := by
  exact Cuatro.resultado num (add_pos_of_right (opow_pos _ omega0_pos) _)
    (opow_pos _ omega0_pos) (opow_pos _ omega0_pos) (opow_pos _ omega0_pos)
    (fun _ k => intervalo k ((opow_le_opow_iff_right one_lt_omega0).mpr p))
    (fun _ k => intervalo k ((opow_le_opow_iff_right one_lt_omega0).mpr q))
    (fun _ k => intervalo k ((opow_le_opow_iff_right one_lt_omega0).mpr r))

end Particion592.Rangos
#check Particion592.Rangos.negativo_cuatro
#print axioms Particion592.Rangos.negativo_cuatro
