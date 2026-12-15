import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg25extra : Nat := tomaNumero% "datos/P5-25.extra"
noncomputable def pg25M : Mundo := presenta baseL 25 pg25extra

private noncomputable def pg25G : Grupo := tomaGrupo% "datos/P5-25.serie"
private theorem pg25Gf0 : pg25G.t.bien pg25M.n pg25M.w := by decide +kernel
private theorem pg25Gf1 : buscar pg25M pg25G.b pg25G.mascara pg25G.t.a pg25G.d.a pg25G.a := by decide +kernel
private theorem pg25Gf2 : buscar pg25M pg25G.b pg25G.mascara pg25G.t.b pg25G.d.b pg25G.l := by decide +kernel
private theorem pg25Gf3 : buscar pg25M pg25G.b pg25G.mascara pg25G.t.c pg25G.d.c pg25G.c := by decide +kernel
private theorem pg25Gf4 : enlaza pg25M pg25G.t pg25G.d 1 pg25G.u := by decide +kernel
private theorem pg25Gf5 : enlaza pg25M pg25G.t pg25G.d 2 pg25G.v := by decide +kernel
private theorem pg25Gf6 : enlaza pg25M pg25G.t pg25G.d 3 pg25G.w := by decide +kernel
private theorem reglaspg25G : Reglas pg25M pg25G :=
  ⟨pg25Gf0,pg25Gf1,pg25Gf2,pg25Gf3,pg25Gf4,pg25Gf5,pg25Gf6⟩

private noncomputable def pg25F : Placa := tomaPlaca% "datos/P5-25.placa"
private theorem pg25Ff0 : pg25F.normal := by decide +kernel
private theorem pg25Ff1 : sinLetras pg25F.n pg25F.nodos := by decide +kernel
private theorem pg25Ff2 : pg25F.giros := by decide +kernel
private theorem pg25Ff3 : seguidas pg25F.m pg25F.nodos pg25F.cola pg25F.reforzar := by decide +kernel
private theorem pg25Ff4 : presenteEn pg25F.n pg25F.nodos pg25F.pago pg25F.acierto := by decide +kernel
private theorem pg25Ff5 : presenteEn pg25F.n pg25F.nodos pg25F.falta pg25F.fallo := by decide +kernel
private theorem pg25Ff6 : buscar pg25M pg25G.b pg25G.mascara pg25F.idiomas pg25F.destinos pg25F.busqueda := by decide +kernel
private theorem pg25Ff7 : saltos pg25M pg25F.n pg25F.nodos pg25F.falta pg25F.idiomas pg25F.destinos := by decide +kernel
private theorem pg25Ff8 : bordes pg25M.n pg25F.n pg25G.t pg25F.nodos pg25F.pago pg25F.cola := by decide +kernel
private theorem pg25Ff9 : pg25F.publica := by decide +kernel
private theorem listapg25F : Lista pg25M pg25G pg25F :=
  ⟨pg25Ff0,pg25Ff1,pg25Ff2,pg25Ff3,pg25Ff4,pg25Ff5,pg25Ff6,pg25Ff7,pg25Ff8,pg25Ff9⟩

private noncomputable def pg25T : TablaProducto := tomaProducto% "datos/P5-25.prod"
private theorem pg25Tf0 : pg25M.w=28 := by decide +kernel
private theorem pg25Tf1 : acaba pg25M.n pg25T.t := by decide +kernel
private theorem pg25Tf2 : registro pg25M.m pg25T.inicio.cant pg25T.t pg25T.inicio.datos := by decide +kernel
private theorem pg25Tf3 : indica pg25M.m pg25T.lista pg25T.inicio.control := by decide +kernel
private theorem pg25Tf4 : carga pg25M.m pg25T.lista pg25T.t pg25T.v pg25T.completar := by decide +kernel
private theorem pg25Tf5 : buscar pg25M pg25T.b pg25T.mascara pg25T.t.a pg25T.d.x pg25T.da := by decide +kernel
private theorem pg25Tf6 : buscar pg25M pg25T.b pg25T.mascara pg25T.t.b pg25T.d.y pg25T.db := by decide +kernel
private theorem pg25Tf7 : enLetra pg25M pg25T.t pg25T.d 1 pg25T.uno := by decide +kernel
private theorem pg25Tf8 : enLetra pg25M pg25T.t pg25T.d 2 pg25T.dos := by decide +kernel
private theorem pg25Tf9 : enLetra pg25M pg25T.t pg25T.d 3 pg25T.tres := by decide +kernel
private theorem pg25Tf10 : porTres pg25M pg25T.t pg25T.v pg25T.d pg25T.separador := by decide +kernel
private theorem prodpg25T : Probada pg25M pg25T :=
  ⟨pg25Tf0,pg25Tf1,pg25Tf2,pg25Tf3,pg25Tf4,pg25Tf5,pg25Tf6,pg25Tf7,pg25Tf8,pg25Tf9,pg25Tf10⟩

private noncomputable def pg25Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-25-0.ped"
private theorem okpg25Y0 : pg25Y0.todas
    (Testigo.ver columnas pg25F.carta pg25T.inicio sinGiros) := by decide +kernel

private noncomputable def pg25Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-25-1.ped"
private theorem okpg25Y1 : pg25Y1.todas
    (Testigo.ver columnas pg25F.carta pg25T.inicio sinGiros) := by decide +kernel

private noncomputable def pg25Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-25-2.ped"
private theorem okpg25Y2 : pg25Y2.todas
    (Testigo.ver columnas pg25F.carta pg25T.inicio sinGiros) := by decide +kernel

private noncomputable def pg25Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-25-3.ped"
private theorem okpg25Y3 : pg25Y3.todas
    (Testigo.ver columnas pg25F.carta pg25T.inicio sinGiros) := by decide +kernel

private noncomputable def pg25Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-25-4.ped"
private theorem okpg25Y4 : pg25Y4.todas
    (Testigo.ver columnas pg25F.carta pg25T.inicio sinGiros) := by decide +kernel

noncomputable def pg25Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg25Y0) (bancoP pg25Y1)) (Coleccion.rama (bancoP pg25Y2) (Coleccion.rama (bancoP pg25Y3) (bancoP pg25Y4))))

theorem pg25Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg25M A 25) :
    Acredita (Excepcion A columnas) pg25Banco := by
  have a := listapg25F.menu reglaspg25G (M:=A) h
  have u := prodpg25T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg25Y0) (aceptaP z a u (no_gira _) okpg25Y1)) (acreditar (aceptaP z a u (no_gira _) okpg25Y2) (acreditar (aceptaP z a u (no_gira _) okpg25Y3) (aceptaP z a u (no_gira _) okpg25Y4))))

#print axioms pg25Verificado

end Particion592.Nucleo.Caso5
