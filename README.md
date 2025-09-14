# Password Manager

A simple, secure, local password manager built with Go and the Fyne GUI toolkit.

## Description

This project is a desktop application for managing your passwords securely on your local machine. It provides a graphical user interface to store, organize, and retrieve your login credentials. All sensitive data is encrypted using modern, strong cryptographic algorithms before being written to disk.

## Features

- **User Authentication**: Secure user registration and login system.
- **Account Lockout**: Automatically locks accounts after multiple failed login attempts.
- **Strong Encryption**: Passwords and other entry data are encrypted using AES-256-CBC.
- **Data Integrity**: HMAC-SHA256 is used to ensure that encrypted data is not tampered with (Encrypt-then-MAC).
- **Secure Key Derivation**: The master encryption key is derived from your password using Argon2id.
- **Local Storage**: All data is stored locally in a `.pass-manager-data` directory in your user's home folder.
- **Password Generator**: Includes a built-in tool to generate strong, random passwords.
- **Cross-Platform**: Built with Fyne, which supports Windows, macOS, and Linux.

## Security

Security is a top priority for this password manager. Here’s a breakdown of the security mechanisms in place:

- **Master Password Hashing**: Your master password is never stored directly. Instead, it is hashed using **bcrypt**.
- **Key Derivation**: The key used to encrypt and decrypt your passwords is derived from your master password and a unique salt for each user, using **Argon2id**, a modern and secure key derivation function.
- **Entry Encryption**: Each password entry is encrypted using **AES-256-CBC**. A unique Initialization Vector (IV) is generated for each encryption operation.
- **Authenticated Encryption**: The encrypted data is protected by an **HMAC-SHA256** tag to prevent tampering and ensure data integrity. The application verifies the integrity of the data before attempting decryption.
- **Secure Memory Handling**: The application attempts to clear sensitive data like the master key and decrypted passwords from memory as soon as they are no longer needed.

## Getting Started

Follow these instructions to get a copy of the project up and running on your local machine.

### Prerequisites

- [Go](https://golang.org/doc/install) (version 1.14 or later is recommended)
- A C compiler (like GCC) for Fyne's dependencies.
  - **On Debian/Ubuntu**: `sudo apt-get install build-essential libgl1-mesa-dev`
  - **On Fedora**: `sudo dnf groupinstall "Development Tools"`
  - **On macOS**: Install Xcode Command Line Tools.
  - **On Windows**: Install TDM-GCC or MSYS2.

### Installation

1. Clone the repository:
   ```sh
   git clone <repository-url>
   cd pass-manager
   ```
2. Tidy the dependencies:
   ```sh
   go mod tidy
   ```
3. Build the application:
   ```sh
   go build .
   ```
4. Run the application:
   ```sh
   ./pass-manager
   ```

## Usage

1.  **Register**: On the first run, create a new user account with a strong master password.
2.  **Login**: Log in with your username and master password.
3.  **Add Entries**: Click "Add New Entry" to create a new password entry. Fill in the details and save.
4.  **View/Copy Passwords**: Select an entry from the list and click "View/Copy Password" to see or copy the decrypted password to your clipboard. The clipboard is automatically cleared after 30 seconds.
5.  **Generate Passwords**: Use the built-in password generator to create strong passwords for new accounts.
6.  **Logout**: Click the "Logout" button to securely log out, which clears all sensitive data from memory.

## Dependencies

- [Fyne](httpsf://fyne.io/): A cross-platform GUI toolkit for Go.
- [golang.org/x/crypto](https://pkg.go.dev/golang.org/x/crypto): Go's supplementary cryptography libraries, used for `bcrypt` and `argon2`.

## License

This project is licensed under the MIT License - see the [LICENSE](LICENSE) file for details.
