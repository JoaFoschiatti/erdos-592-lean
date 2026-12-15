import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg23extra : Nat := tomaNumero% "datos/P5-23.extra"
noncomputable def pg23M : Mundo := presenta baseL 23 pg23extra

private noncomputable def pg23G : Grupo := tomaGrupo% "datos/P5-23.serie"
private theorem pg23Gf0 : pg23G.t.bien pg23M.n pg23M.w := by decide +kernel
private theorem pg23Gf1 : buscar pg23M pg23G.b pg23G.mascara pg23G.t.a pg23G.d.a pg23G.a := by decide +kernel
private theorem pg23Gf2 : buscar pg23M pg23G.b pg23G.mascara pg23G.t.b pg23G.d.b pg23G.l := by decide +kernel
private theorem pg23Gf3 : buscar pg23M pg23G.b pg23G.mascara pg23G.t.c pg23G.d.c pg23G.c := by decide +kernel
private theorem pg23Gf4 : enlaza pg23M pg23G.t pg23G.d 1 pg23G.u := by decide +kernel
private theorem pg23Gf5 : enlaza pg23M pg23G.t pg23G.d 2 pg23G.v := by decide +kernel
private theorem pg23Gf6 : enlaza pg23M pg23G.t pg23G.d 3 pg23G.w := by decide +kernel
private theorem reglaspg23G : Reglas pg23M pg23G :=
  ⟨pg23Gf0,pg23Gf1,pg23Gf2,pg23Gf3,pg23Gf4,pg23Gf5,pg23Gf6⟩

private noncomputable def pg23F : Placa := tomaPlaca% "datos/P5-23.placa"
private theorem pg23Ff0 : pg23F.normal := by decide +kernel
private theorem pg23Ff1 : sinLetras pg23F.n pg23F.nodos := by decide +kernel
private theorem pg23Ff2 : pg23F.giros := by decide +kernel
private theorem pg23Ff3 : seguidas pg23F.m pg23F.nodos pg23F.cola pg23F.reforzar := by decide +kernel
private theorem pg23Ff4 : presenteEn pg23F.n pg23F.nodos pg23F.pago pg23F.acierto := by decide +kernel
private theorem pg23Ff5 : presenteEn pg23F.n pg23F.nodos pg23F.falta pg23F.fallo := by decide +kernel
private theorem pg23Ff6 : buscar pg23M pg23G.b pg23G.mascara pg23F.idiomas pg23F.destinos pg23F.busqueda := by decide +kernel
private theorem pg23Ff7 : saltos pg23M pg23F.n pg23F.nodos pg23F.falta pg23F.idiomas pg23F.destinos := by decide +kernel
private theorem pg23Ff8 : bordes pg23M.n pg23F.n pg23G.t pg23F.nodos pg23F.pago pg23F.cola := by decide +kernel
private theorem pg23Ff9 : pg23F.publica := by decide +kernel
private theorem listapg23F : Lista pg23M pg23G pg23F :=
  ⟨pg23Ff0,pg23Ff1,pg23Ff2,pg23Ff3,pg23Ff4,pg23Ff5,pg23Ff6,pg23Ff7,pg23Ff8,pg23Ff9⟩

private noncomputable def pg23T : TablaProducto := tomaProducto% "datos/P5-23.prod"
private theorem pg23Tf0 : pg23M.w=28 := by decide +kernel
private theorem pg23Tf1 : acaba pg23M.n pg23T.t := by decide +kernel
private theorem pg23Tf2 : registro pg23M.m pg23T.inicio.cant pg23T.t pg23T.inicio.datos := by decide +kernel
private theorem pg23Tf3 : indica pg23M.m pg23T.lista pg23T.inicio.control := by decide +kernel
private theorem pg23Tf4 : carga pg23M.m pg23T.lista pg23T.t pg23T.v pg23T.completar := by decide +kernel
private theorem pg23Tf5 : buscar pg23M pg23T.b pg23T.mascara pg23T.t.a pg23T.d.x pg23T.da := by decide +kernel
private theorem pg23Tf6 : buscar pg23M pg23T.b pg23T.mascara pg23T.t.b pg23T.d.y pg23T.db := by decide +kernel
private theorem pg23Tf7 : enLetra pg23M pg23T.t pg23T.d 1 pg23T.uno := by decide +kernel
private theorem pg23Tf8 : enLetra pg23M pg23T.t pg23T.d 2 pg23T.dos := by decide +kernel
private theorem pg23Tf9 : enLetra pg23M pg23T.t pg23T.d 3 pg23T.tres := by decide +kernel
private theorem pg23Tf10 : porTres pg23M pg23T.t pg23T.v pg23T.d pg23T.separador := by decide +kernel
private theorem prodpg23T : Probada pg23M pg23T :=
  ⟨pg23Tf0,pg23Tf1,pg23Tf2,pg23Tf3,pg23Tf4,pg23Tf5,pg23Tf6,pg23Tf7,pg23Tf8,pg23Tf9,pg23Tf10⟩

private noncomputable def pg23Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-23-0.ped"
private theorem okpg23Y0 : pg23Y0.todas
    (Testigo.ver columnas pg23F.carta pg23T.inicio sinGiros) := by decide +kernel

private noncomputable def pg23Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-23-1.ped"
private theorem okpg23Y1 : pg23Y1.todas
    (Testigo.ver columnas pg23F.carta pg23T.inicio sinGiros) := by decide +kernel

private noncomputable def pg23Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-23-2.ped"
private theorem okpg23Y2 : pg23Y2.todas
    (Testigo.ver columnas pg23F.carta pg23T.inicio sinGiros) := by decide +kernel

private noncomputable def pg23Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-23-3.ped"
private theorem okpg23Y3 : pg23Y3.todas
    (Testigo.ver columnas pg23F.carta pg23T.inicio sinGiros) := by decide +kernel

private noncomputable def pg23Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-23-4.ped"
private theorem okpg23Y4 : pg23Y4.todas
    (Testigo.ver columnas pg23F.carta pg23T.inicio sinGiros) := by decide +kernel

noncomputable def pg23Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg23Y0) (bancoP pg23Y1)) (Coleccion.rama (bancoP pg23Y2) (Coleccion.rama (bancoP pg23Y3) (bancoP pg23Y4))))

theorem pg23Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg23M A 23) :
    Acredita (Excepcion A columnas) pg23Banco := by
  have a := listapg23F.menu reglaspg23G (M:=A) h
  have u := prodpg23T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg23Y0) (aceptaP z a u (no_gira _) okpg23Y1)) (acreditar (aceptaP z a u (no_gira _) okpg23Y2) (acreditar (aceptaP z a u (no_gira _) okpg23Y3) (aceptaP z a u (no_gira _) okpg23Y4))))

#print axioms pg23Verificado

end Particion592.Nucleo.Caso5
