At the end of an export function, [-clear-regs] clears the caller-saved
registers that hold no result, vector registers included, and on x86-64 the
MMX registers that the function writes. [-clear-regs-fence] adds a speculation
barrier. [-check-boundary] accepts an export only if it ends with one.

x86-64:

  $ ../../jasminc -arch x86-64 -system linux -clear-regs-fence -check-boundary 1 x86_64.jazz -o x86.s
  check-boundary: boundary PASS (depth 1, cap 1)
  $ sed -n '/^boundary:/,/ret$/p' x86.s | tr '\t' ' '
  boundary:
   movq %rsp, %r10
   andq $-8, %rsp
   vmovdqu (%rdi), %ymm0
   vpxor 32(%rdi), %ymm0, %ymm0
   vmovdqu %ymm0, (%rdi)
   movq %rsi, %rax
   movq %rax, %mm0
   movq (%rdi), %rcx
   call .Lmix$1
  .Lboundary$1:
   movq %mm0, %rax
   addq %rax, %rcx
   movq %rcx, %rax
   movq %r10, %rsp
   xorl %ecx, %ecx
   xorl %edx, %edx
   xorl %esi, %esi
   xorl %edi, %edi
   xorl %r8d, %r8d
   xorl %r9d, %r9d
   xorl %r10d, %r10d
   xorl %r11d, %r11d
   vpxor %ymm0, %ymm0, %ymm0
   vpxor %ymm1, %ymm1, %ymm1
   vpxor %ymm2, %ymm2, %ymm2
   vpxor %ymm3, %ymm3, %ymm3
   vpxor %ymm4, %ymm4, %ymm4
   vpxor %ymm5, %ymm5, %ymm5
   vpxor %ymm6, %ymm6, %ymm6
   vpxor %ymm7, %ymm7, %ymm7
   vpxor %ymm8, %ymm8, %ymm8
   vpxor %ymm9, %ymm9, %ymm9
   vpxor %ymm10, %ymm10, %ymm10
   vpxor %ymm11, %ymm11, %ymm11
   vpxor %ymm12, %ymm12, %ymm12
   vpxor %ymm13, %ymm13, %ymm13
   vpxor %ymm14, %ymm14, %ymm14
   vpxor %ymm15, %ymm15, %ymm15
   movq %rcx, %mm0
   emms
   cmpq %rcx, %rcx
   lfence
   ret
  $ ../../jasminc -arch x86-64 -system linux -clear-regs x86_64.jazz -o x86-nofence.s
  $ diff x86.s x86-nofence.s
  48d47
  < 	lfence
  [1]
  $ ../../jasminc -arch x86-64 -system linux -check-boundary 1 x86_64.jazz
  check-boundary: boundary FAIL (depth 1, cap 1): the last instruction of the body is not a fence: mov RSP, R10
  [1]
  $ ../../jasminc -arch x86-64 -system linux -clear-regs -check-boundary 1 x86_64.jazz
  check-boundary: boundary FAIL (depth 1, cap 1): the last instruction of the body is not a fence: cmp RCX, RCX
  [1]
  $ ../../jasminc -arch x86-64 -system linux -clear-regs-fence -check-boundary 0 x86_64.jazz
  check-boundary: boundary FAIL (depth 1, cap 0): call depth 1 is above the cap 0
  [1]

ARMv8-A:

  $ ../../jasminc -arch armv8a -system linux -clear-regs-fence -check-boundary 1 armv8a.jazz -o arm.s
  check-boundary: boundary PASS (depth 1, cap 1)
  $ sed -n '/^boundary:/,/ret$/p' arm.s | tr '\t' ' '
  boundary:
   str  x30, [sp, #-16]!
   ldr  q0, [x0]
   ldr  q1, [x0, #16]
   eor  v0.16b, v0.16b, v1.16b
   str  q0, [x0]
   ldr  x0, [x0]
   bl   .Lmix$1
  .Lboundary$1:
   mov  x1, #0
   mov  x2, #0
   mov  x3, #0
   mov  x4, #0
   mov  x5, #0
   mov  x6, #0
   mov  x7, #0
   mov  x8, #0
   mov  x9, #0
   mov  x10, #0
   mov  x11, #0
   mov  x12, #0
   mov  x13, #0
   mov  x14, #0
   mov  x15, #0
   mov  x16, #0
   mov  x17, #0
   movi v0.2d, #0
   movi v1.2d, #0
   movi v2.2d, #0
   movi v3.2d, #0
   movi v4.2d, #0
   movi v5.2d, #0
   movi v6.2d, #0
   movi v7.2d, #0
   movi v16.2d, #0
   movi v17.2d, #0
   movi v18.2d, #0
   movi v19.2d, #0
   movi v20.2d, #0
   movi v21.2d, #0
   movi v22.2d, #0
   movi v23.2d, #0
   movi v24.2d, #0
   movi v25.2d, #0
   movi v26.2d, #0
   movi v27.2d, #0
   movi v28.2d, #0
   movi v29.2d, #0
   movi v30.2d, #0
   movi v31.2d, #0
   cmp  x1, x1
   dsb sy
   isb
   ldr  x30, [sp], #16
   ret
  $ ../../jasminc -arch armv8a -system linux -clear-regs armv8a.jazz -o arm-nofence.s
  $ diff arm.s arm-nofence.s
  55,56d54
  < 	dsb sy
  < 	isb
  [1]
  $ ../../jasminc -arch armv8a -system linux -check-boundary 1 armv8a.jazz
  check-boundary: boundary FAIL (depth 1, cap 1): the last instruction of the body is not a fence: LABEL external L1
  [1]
  $ ../../jasminc -arch armv8a -system linux -clear-regs -check-boundary 1 armv8a.jazz
  check-boundary: boundary FAIL (depth 1, cap 1): the last instruction of the body is not a fence: CMP x1, x1
  [1]
  $ ../../jasminc -arch armv8a -system linux -clear-regs-fence -check-boundary 0 armv8a.jazz
  check-boundary: boundary FAIL (depth 1, cap 0): call depth 1 is above the cap 0
  [1]

The other architectures have no register clearing:

  $ ../../jasminc -arch cortex-m4 -system linux -clear-regs other.jazz
  warning: support of the ARM M-profile architectures is experimental
  "other.jazz", line 1 (0-55):
  compilation error in function f:
  clear registers: register clearing is not supported on this architecture
  [1]
  $ ../../jasminc -arch riscv -system linux -clear-regs other.jazz
  warning: support of the RISC-V architecture is experimental
  "other.jazz", line 1 (0-55):
  compilation error in function f:
  clear registers: register clearing is not supported on this architecture
  [1]
